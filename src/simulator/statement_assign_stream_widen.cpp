#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/class_object.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_internal.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_member_path.h"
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

void ReportAssocTakesStream(SourceLoc loc, SimContext& ctx) {
  ctx.GetDiag().Error(loc,
                      "an associative array cannot take the bits of a stream",
                      Subclause("6.24.3"));
}

bool ReportedStreamIntoAssoc(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (stmt->rhs->kind != ExprKind::kStreamingConcat ||
      FindAssocArrayOfBase(stmt->lhs, ctx, arena) == nullptr) {
    return false;
  }
  ReportAssocTakesStream(stmt->lhs->range.start, ctx);
  return true;
}

bool IsArrayBitStreamCast(const Expr* expr) {
  return expr->kind == ExprKind::kCast &&
         expr->lhs->kind != ExprKind::kStringLiteral;
}

StreamFit BitStreamFitOf(const Expr* source, SourceLoc stream_loc) {
  if (source->kind == ExprKind::kCast)
    return {.loc = source->range.start, .cast = source};
  return {.loc = stream_loc, .cast = nullptr};
}

Logic4Vec BitStreamSource(const Expr* source, SimContext& ctx, Arena& arena) {
  if (source->kind == ExprKind::kCast)
    return PackBitStreamOperand(source->lhs, ctx, arena);
  return EvalExpr(source, ctx, arena);
}

bool StreamFitsTarget(const StreamFit& fit, const Logic4Vec& stream,
                      size_t target_width, SimContext& ctx) {
  if (fit.cast == nullptr) {
    if (stream.width <= target_width) return true;
    ctx.GetDiag().Error(
        fit.loc,
        "streaming concatenation source is wider than the fixed-size target",
        Subclause("11.4.14"));
    return false;
  }
  if (stream.width == target_width) return true;
  ctx.GetDiag().Error(
      fit.loc,
      std::format("bit-stream cast to '{}': the source streams {} bits, "
                  "where the type holds {}",
                  fit.cast->text, stream.width, target_width),
      Subclause("6.24.3"));
  return false;
}

static bool StreamFillsWholeElements(const StreamFit& fit,
                                     const Logic4Vec& stream,
                                     uint32_t elem_width, SimContext& ctx) {
  if (fit.cast == nullptr || stream.width % elem_width == 0) return true;
  ctx.GetDiag().Error(
      fit.loc,
      std::format("bit-stream cast to '{}': the {}-bit source is no whole "
                  "number of its {}-bit elements",
                  fit.cast->text, stream.width, elem_width),
      Subclause("6.24.3"));
  return false;
}

void StreamIntoClassArray(const ClassArrayRef& dst, const Logic4Vec& stream,
                          const StreamFit& fit, SimContext& ctx, Arena& arena) {
  const uint32_t kWidth = dst.prop->width;
  size_t count = ClassArrayLeafCount(dst);
  if (dst.prop->is_dynamic) {
    if (!StreamFillsWholeElements(fit, stream, kWidth, ctx)) return;
    count = (stream.width + kWidth - 1) / kWidth;
  } else if (!StreamFitsTarget(fit, stream, count * kWidth, ctx)) {
    return;
  }
  StoreClassArrayLeafValues(
      dst, SplitStreamLeftToRight(stream, kWidth, count, arena), ctx, arena);
}

static bool TryStreamToClassArray(const Stmt* stmt, const StreamFit& fit,
                                  SimContext& ctx, Arena& arena) {
  ClassArrayRef dst;
  if (!ResolveClassArray(stmt->lhs, ctx, arena, dst)) return false;
  StreamIntoClassArray(dst, BitStreamSource(stmt->rhs, ctx, arena), fit, ctx,
                       arena);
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
  if (found == nullptr || found->is_dynamic) return false;
  prefix = std::string(key);
  info = *found;
  return true;
}

static bool LeafIsString(const std::string& prefix, const ArrayInfo& info,
                         SimContext& ctx) {
  return ctx.FindVariable(prefix + ArrayElementSuffixAt(info, 0))->is_string;
}

bool HoldsDynamicItems(const std::string& prefix, const ArrayInfo& info,
                       SimContext& ctx) {
  return info.elements_are_queues || LeafIsString(prefix, info, ctx);
}

static bool CopiesCompatibleArray(const Expr* operand,
                                  const FixedArrayStreamTarget& target,
                                  SimContext& ctx, Arena& arena) {
  if (operand->kind != ExprKind::kIdentifier &&
      operand->kind != ExprKind::kMemberAccess) {
    return false;
  }
  const std::string kSource(ArrayRootKey(operand, arena));
  const ArrayInfo* src = ctx.FindArrayInfo(kSource);
  if (src == nullptr ||
      src->elements_are_queues != target.info.elements_are_queues ||
      ArrayElementCount(*src) != ArrayElementCount(target.info) ||
      LeafIsString(kSource, *src, ctx) !=
          LeafIsString(target.prefix, target.info, ctx)) {
    return false;
  }
  return CopyNamedArray(target.fit.loc, target.prefix, kSource, ctx);
}

static uint32_t FirstItemElementWidth(const FixedArrayStreamTarget& target,
                                      SimContext& ctx) {
  const QueueObject* queue =
      ctx.FindQueue(target.prefix + ArrayElementSuffixAt(target.info, 0));
  return queue != nullptr && queue->elem_width != 0 ? queue->elem_width : 8;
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
      StreamIntoQueue(queue, kPart, target.fit.loc, ctx, arena);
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
    if (StreamFillsWholeElements(target.fit, stream,
                                 FirstItemElementWidth(target, ctx), ctx)) {
      StreamIntoDynamicItems(target, stream, ctx, arena);
    }
    return;
  }
  const uint32_t kCount = ArrayElementCount(target.info);
  const uint32_t kWidth = target.info.elem_width;
  if (!StreamFitsTarget(target.fit, stream, size_t{kCount} * kWidth, ctx))
    return;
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

static bool TryStreamToFixedArray(const Stmt* stmt, const StreamFit& fit,
                                  SimContext& ctx, Arena& arena) {
  std::string prefix;
  ArrayInfo info;
  if (!ResolveFixedArrayTarget(stmt->lhs, ctx, arena, prefix, info))
    return false;
  const FixedArrayStreamTarget kTarget{
      .prefix = prefix, .info = info, .fit = fit};
  if (fit.cast != nullptr && HoldsDynamicItems(prefix, info, ctx) &&
      CopiesCompatibleArray(fit.cast->lhs, kTarget, ctx, arena)) {
    return true;
  }
  StreamIntoFixedArray(kTarget, BitStreamSource(stmt->rhs, ctx, arena), ctx,
                       arena);
  return true;
}

bool TryBitStreamToUnpackedTarget(const Stmt* stmt, SimContext& ctx,
                                  Arena& arena) {
  if (stmt->rhs->kind == ExprKind::kStreamingConcat) {
    const StreamFit kFit = BitStreamFitOf(stmt->rhs, stmt->lhs->range.start);
    return TryStreamingConcatToQueueTarget(stmt, ctx, arena) ||
           TryStreamToClassArray(stmt, kFit, ctx, arena) ||
           TryStreamToFixedArray(stmt, kFit, ctx, arena) ||
           ReportedStreamIntoAssoc(stmt, ctx, arena);
  }
  if (!IsArrayBitStreamCast(stmt->rhs)) return false;
  const StreamFit kFit = BitStreamFitOf(stmt->rhs, stmt->lhs->range.start);
  return TryStreamToClassArray(stmt, kFit, ctx, arena) ||
         TryStreamToFixedArray(stmt, kFit, ctx, arena);
}

const StructTypeInfo* StreamTargetLayout(const Expr* lhs, SimContext& ctx) {
  if (lhs->kind == ExprKind::kSelect) return ContainerElementLayout(lhs, ctx);
  if (const StructTypeInfo* layout = StructLayoutOfOperand(lhs, ctx))
    return layout;
  return lhs->is_scope_resolution ? ContainerElementLayout(lhs, ctx) : nullptr;
}

Logic4Vec FitStreamToTarget(const Logic4Vec& stream, const StreamTarget& target,
                            SimContext& ctx, Arena& arena) {
  Logic4Vec unstreamed;
  if (UnstreamIntoDynamicStruct(target.layout, stream, ctx, unstreamed))
    return unstreamed;
  if (target.width == 0) return stream;
  return WidenStreamPackToFixedTarget(stream, target.width, target.loc, ctx,
                                      arena);
}

Logic4Vec FitStreamToProperty(const ClassTypeInfo::PropertyInfo& prop,
                              const Logic4Vec& val, SimContext& ctx,
                              Arena& arena) {
  if (prop.init_expr->kind != ExprKind::kStreamingConcat) return val;
  return FitStreamToTarget(val,
                           {.layout = ctx.FindStructType(prop.type_name),
                            .width = prop.width_is_declared ? prop.width : 0,
                            .loc = prop.init_expr->range.start},
                           ctx, arena);
}

Logic4Vec ApplyStreamPackToTargetWidening(const Stmt* stmt, Logic4Vec rhs_val,
                                          SimContext& ctx, Arena& arena) {
  if (!stmt->rhs || stmt->rhs->kind != ExprKind::kStreamingConcat) {
    return rhs_val;
  }
  Logic4Vec unstreamed;
  if (UnstreamIntoDynamicStruct(StreamTargetLayout(stmt->lhs, ctx), rhs_val,
                                ctx, unstreamed))
    return unstreamed;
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
