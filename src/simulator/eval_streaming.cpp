#include <algorithm>
#include <cstdint>
#include <optional>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "simulator/class_object.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/evaluation.h"
#include "simulator/pattern_match.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/stream_members.h"
#include "simulator/stream_operand.h"
#include "simulator/stream_values.h"

namespace delta {

uint32_t StreamSliceSize(const Expr* size_expr, SimContext& ctx, Arena& arena) {
  if (!size_expr) return 1;
  if (size_expr->kind == ExprKind::kIdentifier &&
      ctx.FindVariable(size_expr->text) == nullptr) {
    return ResolveCastWidth(size_expr->text, ctx);
  }
  auto val = EvalExpr(size_expr, ctx, arena).ToUint64();
  auto sval = static_cast<int64_t>(val);
  if (val == 0 || sval < 0) {
    ctx.GetDiag().Error(size_expr->range.start,
                        "slice_size for streaming operator must be positive",
                        Subclause("11.4.14.2"));
    return 1;
  }
  return static_cast<uint32_t>(val);
}

static void AppendStreamPart(Logic4Vec& stream, uint32_t& bit_pos,
                             const Logic4Vec& part) {
  DepositBitField(stream, bit_pos, part, part.width);
  bit_pos += part.width;
}

struct StreamedBits {
  SimContext& ctx;
  SourceLoc loc;
  std::vector<Logic4Vec> parts;
  uint32_t width;
  std::vector<const ClassObject*> open;
};

static StreamedBits NothingStreamed(const Expr* source, SimContext& ctx) {
  return {.ctx = ctx,
          .loc = source->range.start,
          .parts = {},
          .width = 0,
          .open = {}};
}

static void AppendValues(const std::vector<Logic4Vec>& values,
                         const StreamedKind& kind, StreamedBits& out);

static void AppendObjectMembers(ClassObject& obj, StreamedBits& out) {
  if (std::find(out.open.begin(), out.open.end(), &obj) != out.open.end()) {
    out.ctx.GetDiag().Error(out.loc,
                            "the streamed object holds a handle to itself",
                            Subclause("11.4.14.1"));
    return;
  }
  out.open.push_back(&obj);
  for (const ObjectMember& member : DataMembersOf(obj))
    AppendValues(MemberValues(member, out.ctx), KindOfMember(member, out.ctx),
                 out);
  out.open.pop_back();
}

static void AppendStructure(const Logic4Vec& value,
                            const StructTypeInfo& layout, StreamedBits& out) {
  for (const StreamedPiece& piece : StreamedPieces(layout, out.ctx)) {
    const Logic4Vec kBits = ExtractBitField(out.ctx.GetArena(), value,
                                            piece.bit_offset, piece.width);
    AppendValues(PieceValues(piece, kBits, out.ctx), piece.kind, out);
  }
}

static void AppendValue(const Logic4Vec& value, const StreamedKind& kind,
                        StreamedBits& out) {
  if (kind.handles) {
    ClassObject* obj = out.ctx.GetClassObject(value.ToUint64());
    if (obj != nullptr) AppendObjectMembers(*obj, out);
  } else if (kind.layout != nullptr &&
             value.width == kind.layout->total_width) {
    AppendStructure(value, *kind.layout, out);
  } else {
    out.parts.push_back(value);
    out.width += value.width;
  }
}

static void AppendValues(const std::vector<Logic4Vec>& values,
                         const StreamedKind& kind, StreamedBits& out) {
  if (!values.empty() && (kind.skipped || values.front().is_real)) {
    out.ctx.GetDiag().Error(out.loc,
                            "a value of no bit-stream type is not streamed",
                            Subclause("11.4.14.1"));
    return;
  }
  for (const Logic4Vec& value : values) AppendValue(value, kind, out);
}

static Logic4Vec StreamReorderSlices(const Logic4Vec& concat,
                                     uint32_t total_width, uint32_t slice_size,
                                     Arena& arena) {
  uint32_t nslices = (total_width + slice_size - 1) / slice_size;
  auto result = MakeLogic4Vec(arena, total_width);
  for (uint32_t i = 0; i < nslices; ++i) {
    uint32_t src_start = i * slice_size;
    uint32_t dst_start = total_width > (i + 1) * slice_size
                             ? total_width - (i + 1) * slice_size
                             : 0;
    uint32_t block_width = std::min(slice_size, total_width - src_start);
    DepositBitField(result, dst_start,
                    ExtractBitField(arena, concat, src_start, block_width),
                    block_width);
  }
  return result;
}

static Logic4Vec JoinedParts(const StreamedBits& bits) {
  Logic4Vec joined = MakeLogic4Vec(bits.ctx.GetArena(), bits.width);
  uint32_t bit_pos = 0;
  for (auto it = bits.parts.rbegin(); it != bits.parts.rend(); ++it)
    AppendStreamPart(joined, bit_pos, *it);
  return joined;
}

Logic4Vec EvalStreamingConcat(const Expr* expr, SimContext& ctx, Arena& arena) {
  StreamedBits bits = NothingStreamed(expr, ctx);
  for (const Expr* elem : expr->elements) {
    const Expr* operand = OperandByItsStoredName(elem, ctx);
    const StreamedKind kKind = StreamedKindOf(operand, ctx);
    AppendValues(StreamedValues(operand, kKind, ctx), kKind, bits);
  }
  if (bits.width == 0) return MakeLogic4Vec(arena, 0);
  const Logic4Vec kJoined = JoinedParts(bits);
  if (expr->op != TokenKind::kLtLt) return kJoined;
  const uint32_t kSliceSize = StreamSliceSize(expr->lhs, ctx, arena);
  return StreamReorderSlices(kJoined, bits.width, kSliceSize, arena);
}

Logic4Vec PackBitStreamOperand(const Expr* arg, SimContext& ctx, Arena& arena) {
  const Expr* operand = OperandByItsStoredName(arg, ctx);
  const StreamedKind kKind = StreamedKindOf(operand, ctx);
  const std::optional<std::vector<Logic4Vec>> kElements =
      AggregateValues(operand, ctx);
  if (!kElements && !kKind.handles && kKind.layout == nullptr)
    return EvalExpr(arg, ctx, arena);
  StreamedBits bits = NothingStreamed(arg, ctx);
  AppendValues(kElements ? *kElements : StreamedValues(operand, kKind, ctx),
               kKind, bits);
  return bits.width == 0 ? MakeLogic4Vec(arena, 1) : JoinedParts(bits);
}

Logic4Vec EvalAssignmentPattern(const Expr* expr, SimContext& ctx,
                                Arena& arena) {
  std::vector<Logic4Vec> parts;
  uint32_t total_width = 0;
  for (auto* elem : expr->elements) {
    parts.push_back(EvalExpr(elem, ctx, arena));
    total_width += parts.back().width;
  }
  if (total_width == 0) return MakeLogic4Vec(arena, 0);

  return AssembleConcatParts(parts, total_width, arena);
}

Logic4Vec EvalMatches(const Expr* expr, SimContext& ctx, Arena& arena) {
  std::vector<PatternBinding> bindings;
  PatternMatchEnv env{TokenKind::kKwCase, MatchesClauseValueMatch, ctx, arena,
                      bindings};
  bool match =
      MatchPattern(expr->rhs, PatternSubjectOf(expr->lhs, ctx, arena), env);
  return MakeLogic4VecVal(arena, 1, match ? 1 : 0);
}

}  // namespace delta
