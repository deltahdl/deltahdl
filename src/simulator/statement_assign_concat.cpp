#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/assoc_element.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/select_width.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/subarray_placement.h"
#include "simulator/variable.h"

namespace delta {

const Expr* UnwrapTypedPattern(const Expr* expr) {
  if (expr->kind == ExprKind::kCast &&
      expr->lhs->kind == ExprKind::kAssignmentPattern)
    return expr->lhs;
  return expr;
}

std::vector<const Expr*> SpreadPatternItems(const Expr* pattern,
                                            SimContext& ctx, Arena& arena) {
  std::vector<const Expr*> items;
  for (const Expr* e : pattern->elements) {
    if (!e->is_pattern_replication) {
      items.push_back(e);
      continue;
    }
    uint64_t n = EvalExpr(e->repeat_count, ctx, arena).ToUint64();
    for (uint64_t r = 0; r < n; ++r) {
      items.insert(items.end(), e->elements.begin(), e->elements.end());
    }
  }
  return items;
}

const Expr* TypedUnpackedArrayPattern(const Expr* expr, SimContext& ctx) {
  if (expr->kind != ExprKind::kCast ||
      expr->lhs->kind != ExprKind::kAssignmentPattern)
    return nullptr;
  return NamesUnpackedArrayTypedef(CastTypeKey(expr, ctx), ctx) ? expr->lhs
                                                                : nullptr;
}

const Expr* UnpackedArrayTypedPattern(const Expr* expr, SimContext& ctx) {
  const Expr* pattern = TypedUnpackedArrayPattern(expr, ctx);
  return pattern != nullptr && pattern->pattern_keys.empty() ? pattern
                                                             : nullptr;
}

bool IsKeyedArrayPattern(const Expr* expr, SimContext& ctx) {
  const Expr* pattern = TypedUnpackedArrayPattern(expr, ctx);
  return pattern != nullptr && !pattern->pattern_keys.empty();
}

bool IsConcatLhs(const Expr* lhs) {
  const Expr* pat = UnwrapTypedPattern(lhs);
  return pat->kind == ExprKind::kConcatenation ||
         pat->kind == ExprKind::kAssignmentPattern;
}

uint32_t LhsContextWidth(const Expr* lhs, SimContext& ctx, Arena& arena) {
  return ConcatLhsElemWidth(lhs, ctx, arena);
}

static const AssocArrayObject* ArrayOfEntry(const Expr* base, SimContext& ctx) {
  if (base->kind != ExprKind::kSelect)
    return FindAssocArrayOfBase(base, ctx, ctx.GetArena());
  const AssocArrayObject* outer = ArrayOfEntry(base->base, ctx);
  return outer != nullptr ? outer->element_assoc : nullptr;
}

static const StructTypeInfo* LayoutOfElementsIn(const Expr* array,
                                                SimContext& ctx) {
  while (array->kind == ExprKind::kSelect) array = array->base;
  if (array->kind == ExprKind::kMemberAccess)
    return ContainerElementLayout(array, ctx);
  const bool kHoldsElements = ctx.FindArrayInfo(array->text) != nullptr ||
                              ctx.FindQueue(array->text) != nullptr;
  return kHoldsElements ? StructLayoutOfName(array->text, ctx) : nullptr;
}

static const StructTypeInfo* SelectedElementLayout(const Expr* lhs,
                                                   SimContext& ctx) {
  if (lhs->kind == ExprKind::kMemberAccess) {
    const StructTypeInfo* element = ContainerElementLayout(lhs, ctx);
    return element != nullptr ? element : MemberStructLayout(lhs, ctx);
  }
  if (lhs->kind != ExprKind::kSelect || lhs->index_end != nullptr)
    return nullptr;
  if (const AssocArrayObject* entries = ArrayOfEntry(lhs->base, ctx))
    return AssocPatternLayout(*entries);
  return LayoutOfWholeElement(LayoutOfElementsIn(lhs->base, ctx),
                              LhsContextWidth(lhs, ctx, ctx.GetArena()));
}

const StructTypeInfo* AssignTargetLayout(const Expr* lhs, SimContext& ctx) {
  return lhs->kind == ExprKind::kIdentifier ? StructLayoutOfName(lhs->text, ctx)
                                            : SelectedElementLayout(lhs, ctx);
}

std::vector<uint32_t> PackedSpansOf(const Variable& var) {
  if (!var.has_packed_range) return {};
  auto span = [](const PackedRange& r) {
    return static_cast<uint32_t>(r.HighIndex() - r.LowIndex() + 1);
  };
  std::vector<uint32_t> spans{span(var.packed_range)};
  for (const PackedRange& dim : var.inner_packed_dims)
    spans.push_back(span(dim));
  return spans;
}

static std::optional<Logic4Vec> PackedVariablePattern(std::string_view name,
                                                      const Expr* pattern,
                                                      SimContext& ctx,
                                                      Arena& arena) {
  const Variable* var = ctx.FindVariable(name);
  if (var == nullptr || !var->has_packed_range ||
      ctx.FindArrayInfo(name) != nullptr || ctx.FindQueue(name) != nullptr)
    return std::nullopt;
  return EvalPackedArrayPattern(pattern, PackedSpansOf(*var), var->value.width,
                                ctx, arena);
}

static Logic4Vec EvalRhsForUnstructuredTarget(const Stmt* stmt,
                                              uint32_t ctx_width,
                                              SimContext& ctx, Arena& arena) {
  if (stmt->rhs->kind == ExprKind::kAssignmentPattern) {
    if (auto packed =
            PackedVariablePattern(stmt->lhs->text, stmt->rhs, ctx, arena))
      return *packed;
  }
  return EvalExpr(stmt->rhs, ctx, arena, ctx_width);
}

static bool AnyBitSet(const Logic4Vec& v) {
  for (uint32_t w = 0; w < v.nwords; ++w) {
    if (v.words[w].aval != 0) return true;
  }
  return false;
}

static bool IsTwoStateIntegerKind(DataTypeKind kind) {
  return kind == DataTypeKind::kBit || kind == DataTypeKind::kByte ||
         kind == DataTypeKind::kShortint || kind == DataTypeKind::kInt ||
         kind == DataTypeKind::kLongint;
}

bool IsRealMemberKind(DataTypeKind kind) {
  return kind == DataTypeKind::kReal || kind == DataTypeKind::kShortreal ||
         kind == DataTypeKind::kRealtime;
}

static std::optional<Logic4Vec> ScalarMemberValue(const Expr* expr,
                                                  const StructTypeInfo& layout,
                                                  SimContext& ctx,
                                                  Arena& arena) {
  if (layout.is_packed) return std::nullopt;
  const StructFieldInfo* field = FindStructField(&layout, expr->rhs->text);
  if (field == nullptr) return std::nullopt;
  if (IsRealMemberKind(field->type_kind) ||
      field->type_kind == DataTypeKind::kString) {
    return MemberStoreBits(EvalExpr(expr->lhs, ctx, arena), field->type_kind,
                           field->width, arena);
  }
  if (!IsTwoStateIntegerKind(field->type_kind)) return std::nullopt;
  Logic4Vec value =
      OwnRhsWords(ResizeToWidth(EvalExpr(expr->lhs, ctx, arena, field->width),
                                field->width, arena),
                  arena);
  CoerceTo2State(value);
  return value;
}

std::optional<Logic4Vec> EvalTaggedForLayout(const Expr* expr,
                                             const StructTypeInfo& layout,
                                             SimContext& ctx, Arena& arena) {
  if (expr->kind == ExprKind::kTernary) {
    Logic4Vec cond = EvalExpr(expr->condition, ctx, arena);
    if (!cond.IsKnown()) return std::nullopt;
    return EvalTaggedForLayout(
        AnyBitSet(cond) ? expr->true_expr : expr->false_expr, layout, ctx,
        arena);
  }
  if (expr->kind != ExprKind::kTagged || expr->lhs == nullptr)
    return std::nullopt;
  const auto kArray =
      std::ranges::find_if(layout.fields, [expr](const StructFieldInfo& field) {
        return field.name == expr->rhs->text && HoldsElements(field);
      });
  if (kArray != layout.fields.end())
    return EvalStructMemberValue(expr->lhs, *kArray, ctx, arena);
  const StructTypeInfo* member = TaggedMemberLayout(layout, expr->rhs->text);
  if (member == nullptr) return ScalarMemberValue(expr, layout, ctx, arena);
  if (expr->lhs->kind == ExprKind::kAssignmentPattern)
    return EvalStructPatternValue(expr->lhs, member, ctx, arena);
  return EvalTaggedForLayout(expr->lhs, *member, ctx, arena);
}

Logic4Vec EvalTaggedOrPlain(const Expr* init, const StructTypeInfo* layout,
                            SimContext& ctx, Arena& arena,
                            uint32_t context_width) {
  if (layout != nullptr) {
    if (auto tagged = EvalTaggedForLayout(init, *layout, ctx, arena))
      return *tagged;
    const Expr* pattern = UnwrapTypedPattern(init);
    if (pattern->kind == ExprKind::kAssignmentPattern)
      return EvalStructPatternValue(pattern, layout, ctx, arena);
  }
  return EvalExpr(init, ctx, arena, context_width);
}

bool TakesTargetType(const Expr* rhs) {
  return rhs->kind == ExprKind::kTagged ||
         UnwrapTypedPattern(rhs)->kind == ExprKind::kAssignmentPattern;
}

Logic4Vec EvalRhsWithStructContext(const Stmt* stmt, SimContext& ctx,
                                   Arena& arena) {
  uint32_t ctx_width = LhsContextWidth(stmt->lhs, ctx, arena);
  const StructTypeInfo* element = TakesTargetType(stmt->rhs)
                                      ? SelectedElementLayout(stmt->lhs, ctx)
                                      : nullptr;
  if (element != nullptr)
    return EvalTaggedOrPlain(stmt->rhs, element, ctx, arena, ctx_width);
  if (stmt->lhs->kind != ExprKind::kIdentifier) {
    return EvalExpr(stmt->rhs, ctx, arena, ctx_width);
  }
  if (const StructTypeInfo* sinfo = StructLayoutOfName(stmt->lhs->text, ctx)) {
    if (auto tagged = EvalTaggedForLayout(stmt->rhs, *sinfo, ctx, arena))
      return *tagged;
  }
  auto* inner = UnwrapTypedPattern(stmt->rhs);
  if (inner->kind != ExprKind::kAssignmentPattern)
    return EvalExpr(stmt->rhs, ctx, arena, ctx_width);
  const StructTypeInfo* sinfo = StructLayoutOfName(stmt->lhs->text, ctx);
  if (!sinfo) sinfo = ContainerElementLayout(stmt->lhs, ctx);
  if (sinfo != nullptr) return EvalStructPatternValue(inner, sinfo, ctx, arena);
  return EvalRhsForUnstructuredTarget(stmt, ctx_width, ctx, arena);
}

static const ClassTypeInfo::PropertyInfo* StaticOfAContainingClass(
    const ClassTypeInfo* cls, std::string_view name) {
  const ClassTypeInfo* owner = cls->StaticPropertyOwner(name);
  return owner != nullptr ? owner->FindProperty(name) : nullptr;
}

const ClassTypeInfo::PropertyInfo* PropertyNamedInMethod(const Expr* e,
                                                         SimContext& ctx) {
  const ClassTypeInfo* method_cls = ctx.CurrentMethodClass();
  if (method_cls == nullptr || e->kind != ExprKind::kIdentifier ||
      ctx.FindLocalVariable(e->text) != nullptr)
    return nullptr;
  const ClassTypeInfo::PropertyInfo* prop = method_cls->FindProperty(e->text);
  const ClassObject* self = ctx.CurrentThis();
  if (prop == nullptr || self == nullptr)
    return StaticOfAContainingClass(method_cls, e->text);
  return self->BoundProperty(prop);
}

bool NamesMethodProperty(const Expr* e, SimContext& ctx) {
  return PropertyNamedInMethod(e, ctx) != nullptr;
}

uint32_t ConcatLhsElemWidth(const Expr* lhs, SimContext& ctx, Arena& arena) {
  const Expr* e = UnwrapTypedPattern(lhs);
  if (const auto* prop = PropertyNamedInMethod(e, ctx))
    return prop->width_is_declared ? prop->width : 0;
  if (e->kind == ExprKind::kConcatenation ||
      e->kind == ExprKind::kAssignmentPattern) {
    uint32_t total = 0;
    for (const auto* sub : e->elements)
      total += ConcatLhsElemWidth(sub, ctx, arena);
    return total;
  }
  if (e->kind == ExprKind::kSelect) return DeclaredSelectWidth(e, ctx, arena);
  auto* var = ResolveLhsVariable(e, ctx);
  if (var != nullptr) return var->value.width;
  if (e->kind != ExprKind::kMemberAccess) return 0;
  const StructFieldInfo* member = ResolveSelectedElementMember(e, ctx).field;
  return member != nullptr ? member->width : FieldLhsWidth(e, ctx);
}

bool ConcatLhsElemHasWritableBits(const Expr* e, const Variable& var,
                                  SimContext& ctx, Arena& arena) {
  if (e->kind != ExprKind::kSelect) return true;
  return SelectStorageBits(var, e, ctx, arena).width > 0;
}

static void WriteConcatLhsElement(const Expr* el, Logic4Vec& slice,
                                  SimContext& ctx, Arena& arena) {
  if (el->kind == ExprKind::kSelect) {
    TrySelectBlockingAssign(el, slice, ctx, arena);
    return;
  }
  if (NamesMethodProperty(el, ctx)) {
    WriteMethodProperty(el, slice, ctx, arena);
    return;
  }
  auto* var = ResolveLhsVariable(el, ctx);
  if (var == nullptr) {
    if (el->kind == ExprKind::kMemberAccess) WriteStructField(el, slice, ctx);
    return;
  }
  if (var->is_forced) return;
  var->value = slice;
  var->NotifyWatchers();
}

Logic4Vec RoundedForConcatLhs(const Expr* lhs, const Logic4Vec& rhs_val,
                              SimContext& ctx, Arena& arena) {
  if (!rhs_val.is_real) return rhs_val;
  return RoundedIfReal(rhs_val, LhsContextWidth(lhs, ctx, arena), arena);
}

static void UnpackConcatLhs(const Expr* lhs, const Logic4Vec& rhs_val,
                            SimContext& ctx, Arena& arena) {
  uint32_t bit_offset = 0;
  for (auto it = lhs->elements.rbegin(); it != lhs->elements.rend(); ++it) {
    const Expr* el = UnwrapTypedPattern(*it);
    uint32_t w = ConcatLhsElemWidth(el, ctx, arena);
    if (w == 0) {
      ReportZeroWidthPartSelect(el, ctx, arena);
      continue;
    }
    Logic4Vec slice = ExtractBitField(arena, rhs_val, bit_offset, w);
    bit_offset += w;
    if (el->kind == ExprKind::kConcatenation ||
        el->kind == ExprKind::kAssignmentPattern) {
      UnpackConcatLhs(el, slice, ctx, arena);
      continue;
    }
    WriteConcatLhsElement(el, slice, ctx, arena);
  }
}

bool TryUnpackConcatLhs(const Expr* lhs, const Logic4Vec& rhs_val,
                        SimContext& ctx, Arena& arena) {
  if (!IsConcatLhs(lhs)) return false;
  UnpackConcatLhs(UnwrapTypedPattern(lhs),
                  RoundedForConcatLhs(lhs, rhs_val, ctx, arena), ctx, arena);
  return true;
}

static void AppendSubarrayLeafNames(const std::string& prefix,
                                    const ArrayInfo& info, size_t d,
                                    std::vector<std::string>& out) {
  uint32_t lo = info.dim_los[d];
  uint32_t size = info.dim_sizes[d];
  bool last = d + 1 == info.dim_sizes.size();
  for (uint32_t i = 0; i < size; ++i) {
    uint32_t addr = info.dim_descending[d] ? lo + size - 1 - i : lo + i;
    std::string child = prefix + "[" + std::to_string(addr) + "]";
    if (last) {
      out.push_back(child);
    } else {
      AppendSubarrayLeafNames(child, info, d + 1, out);
    }
  }
}

size_t StoreSubarrayElements(const SubarrayRef& sub,
                             const std::vector<Logic4Vec>& elems,
                             SimContext& ctx, Arena& arena) {
  std::vector<std::string> leaves;
  AppendSubarrayLeafNames(sub.prefix, sub.info, sub.dim, leaves);
  if (elems.size() != leaves.size()) return leaves.size();
  for (size_t i = 0; i < leaves.size(); ++i) {
    StoreArrayElement(ctx.FindVariable(leaves[i]), elems[i], arena);
  }
  return leaves.size();
}

bool CopyArrayItemToSubarray(const SubarrayRef& sub, const Expr* item,
                             SimContext& ctx, Arena& arena) {
  std::vector<Logic4Vec> elems;
  if (!CollectArrayItemElements(item, ctx, arena, elems) &&
      !CollectCastArray(item, ctx, arena, elems))
    return false;
  if (StoreSubarrayElements(sub, elems, ctx, arena) != elems.size()) {
    ctx.GetDiag().Error(item->range.start,
                        "array size mismatch in assignment to fixed-size array",
                        Subclause("7.6"));
  }
  return true;
}

void DistributeConcatToSubarray(const SubarrayRef& sub, const Expr* concat,
                                SimContext& ctx, Arena& arena) {
  std::vector<Logic4Vec> elems = CollectConcatElements(concat, ctx, arena);
  size_t count = StoreSubarrayElements(sub, elems, ctx, arena);
  if (elems.size() == count) return;
  ctx.GetDiag().Error(concat->range.start,
                      "unpacked array concatenation size mismatch: expected " +
                          std::to_string(count) + " elements, got " +
                          std::to_string(elems.size()),
                      Subclause("10.10"));
}

}  // namespace delta
