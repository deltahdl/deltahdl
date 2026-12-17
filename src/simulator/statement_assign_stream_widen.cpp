#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_internal.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

Logic4Vec RightPadStreamToWidth(const Logic4Vec& stream, uint32_t stream_w,
                                uint32_t total_w, Arena& arena) {
  if (total_w <= stream_w) return stream;
  auto widened = MakeLogic4Vec(arena, total_w);
  uint32_t shift = total_w - stream_w;
  for (uint32_t b = 0; b < stream_w; ++b) {
    uint32_t sw = b / 64, sb = b % 64;
    uint32_t dst_bit = shift + b;
    uint32_t dw = dst_bit / 64, db = dst_bit % 64;
    if (sw < stream.nwords) {
      if ((stream.words[sw].aval >> sb) & 1ull)
        widened.words[dw].aval |= uint64_t{1} << db;
      if ((stream.words[sw].bval >> sb) & 1ull)
        widened.words[dw].bval |= uint64_t{1} << db;
    }
  }
  return widened;
}

Logic4Vec WidenStreamPackToFixedTarget(Logic4Vec stream, uint32_t target_width,
                                       SourceLoc loc, SimContext& ctx,
                                       Arena& arena) {
  uint32_t stream_width = stream.width;
  if (target_width == stream_width) return stream;
  if (target_width < stream_width) {
    ctx.GetDiag().Error(
        loc,
        "streaming concatenation source is wider than the fixed-size target",
        Subclause("11.4.14"));
    return stream;
  }
  return RightPadStreamToWidth(stream, stream_width, target_width, arena);
}

static std::vector<Logic4Vec> SplitStreamLeftToRight(const Logic4Vec& stream,
                                                     uint32_t elem_width,
                                                     size_t count,
                                                     Arena& arena) {
  const auto kTotal = static_cast<uint32_t>(count * elem_width);
  Logic4Vec widened =
      RightPadStreamToWidth(stream, stream.width, kTotal, arena);
  std::vector<Logic4Vec> out;
  out.reserve(count);
  for (size_t k = 0; k < count; ++k) {
    const auto kLow = static_cast<uint32_t>(kTotal - (k + 1) * elem_width);
    out.push_back(ExtractBitField(arena, widened, kLow, elem_width));
  }
  return out;
}

static bool StreamFitsFixedTarget(SourceLoc report_loc, const Logic4Vec& stream,
                                  size_t target_width, SimContext& ctx) {
  if (stream.width <= target_width) return true;
  ctx.GetDiag().Error(
      report_loc,
      "streaming concatenation source is wider than the fixed-size target",
      Subclause("11.4.14"));
  return false;
}

void StreamIntoClassArray(const ClassArrayRef& dst, const Logic4Vec& stream,
                          SourceLoc report_loc, SimContext& ctx, Arena& arena) {
  const uint32_t kWidth = dst.prop->width;
  size_t count = ClassArrayLeafCount(dst);
  if (dst.prop->is_dynamic) {
    count = (stream.width + kWidth - 1) / kWidth;
  } else if (!StreamFitsFixedTarget(report_loc, stream, count * kWidth, ctx)) {
    return;
  }
  StoreClassArrayLeafValues(
      dst, SplitStreamLeftToRight(stream, kWidth, count, arena), ctx, arena);
}

static bool TryStreamToClassArray(const Stmt* stmt, SimContext& ctx,
                                  Arena& arena) {
  ClassArrayRef dst;
  if (!ResolveClassArray(stmt->lhs, ctx, arena, dst)) return false;
  StreamIntoClassArray(dst, EvalExpr(stmt->rhs, ctx, arena),
                       stmt->lhs->range.start, ctx, arena);
  return true;
}

static bool ResolveFixedArrayTarget(const Expr* lhs, SimContext& ctx,
                                    Arena& arena, std::string& prefix,
                                    ArrayInfo& info) {
  if (lhs->kind == ExprKind::kSelect)
    return ResolveSubarraySelect(lhs, ctx, arena, prefix, info);
  if (lhs->kind != ExprKind::kIdentifier &&
      lhs->kind != ExprKind::kMemberAccess) {
    return false;
  }
  std::string_view key = ArrayRootKey(lhs, arena);
  const ArrayInfo* found = ctx.FindArrayInfo(key);
  if (found == nullptr) return false;
  prefix = std::string(key);
  info = *found;
  return true;
}

static bool LeafIsString(const std::string& prefix, const ArrayInfo& info,
                         SimContext& ctx) {
  return ctx.FindVariable(prefix + ArrayElementSuffixAt(info, 0))->is_string;
}

static void StreamIntoDynamicItems(const FixedArrayStreamTarget& target,
                                   const Logic4Vec& stream, SimContext& ctx,
                                   Arena& arena) {
  const uint32_t kCount = ArrayElementCount(target.info);
  for (uint32_t k = 0; k < kCount; ++k) {
    const std::string kName =
        target.prefix + ArrayElementSuffixAt(target.info, k);
    const Logic4Vec kPart = k == 0 ? stream : MakeLogic4Vec(arena, 0);
    if (QueueObject* queue = ctx.FindQueue(kName)) {
      StreamIntoQueue(queue, kPart, target.report_loc, ctx, arena);
      continue;
    }
    Variable* leaf = ctx.FindVariable(kName);
    leaf->value = k == 0
                      ? RightPadStreamToWidth(kPart, kPart.width,
                                              (kPart.width + 7) / 8 * 8, arena)
                      : StringToLogic4Vec(arena, "");
    CoerceTo2State(leaf->value);
    leaf->NotifyWatchers();
  }
  NotifyOwningVar(ctx, target.prefix);
}

void StreamIntoFixedArray(const FixedArrayStreamTarget& target,
                          const Logic4Vec& stream, SimContext& ctx,
                          Arena& arena) {
  if (target.info.elements_are_queues ||
      LeafIsString(target.prefix, target.info, ctx)) {
    StreamIntoDynamicItems(target, stream, ctx, arena);
    return;
  }
  const uint32_t kCount = ArrayElementCount(target.info);
  const uint32_t kWidth = target.info.elem_width;
  if (!StreamFitsFixedTarget(target.report_loc, stream, size_t{kCount} * kWidth,
                             ctx)) {
    return;
  }
  std::vector<Logic4Vec> values =
      SplitStreamLeftToRight(stream, kWidth, kCount, arena);
  for (uint32_t k = 0; k < kCount; ++k) {
    Variable* leaf =
        ctx.FindVariable(target.prefix + ArrayElementSuffixAt(target.info, k));
    leaf->value = values[k];
    if (!leaf->is_4state) CoerceTo2State(leaf->value);
    leaf->NotifyWatchers();
  }
}

static bool TryStreamToFixedArray(const Stmt* stmt, SimContext& ctx,
                                  Arena& arena) {
  std::string prefix;
  ArrayInfo info;
  if (!ResolveFixedArrayTarget(stmt->lhs, ctx, arena, prefix, info))
    return false;
  StreamIntoFixedArray(
      {.prefix = prefix, .info = info, .report_loc = stmt->lhs->range.start},
      EvalExpr(stmt->rhs, ctx, arena), ctx, arena);
  return true;
}

bool TryStreamingConcatToUnpackedTarget(const Stmt* stmt, SimContext& ctx,
                                        Arena& arena) {
  if (stmt->rhs == nullptr || stmt->rhs->kind != ExprKind::kStreamingConcat ||
      stmt->lhs == nullptr) {
    return false;
  }
  return TryStreamingConcatToQueueTarget(stmt, ctx, arena) ||
         TryStreamToClassArray(stmt, ctx, arena) ||
         TryStreamToFixedArray(stmt, ctx, arena);
}

Logic4Vec ApplyStreamPackToTargetWidening(const Stmt* stmt, Logic4Vec rhs_val,
                                          SimContext& ctx, Arena& arena) {
  if (!stmt->rhs || stmt->rhs->kind != ExprKind::kStreamingConcat) {
    return rhs_val;
  }
  if (stmt->lhs->kind == ExprKind::kSelect ||
      stmt->lhs->kind == ExprKind::kMemberAccess) {
    const uint32_t kWidth = LhsContextWidth(stmt->lhs, ctx, arena);
    if (kWidth == 0) return rhs_val;
    return WidenStreamPackToFixedTarget(rhs_val, kWidth, stmt->lhs->range.start,
                                        ctx, arena);
  }
  if (stmt->lhs->kind != ExprKind::kIdentifier) return rhs_val;
  if (ctx.FindArrayInfo(stmt->lhs->text) || ctx.FindQueue(stmt->lhs->text) ||
      ctx.FindAssocArray(stmt->lhs->text)) {
    return rhs_val;
  }
  auto* var = ResolveLhsVariable(stmt->lhs, ctx);
  if (!var || var->is_string || var->value.width == 0) return rhs_val;
  return WidenStreamPackToFixedTarget(rhs_val, var->value.width,
                                      stmt->lhs->range.start, ctx, arena);
}

}  // namespace delta
