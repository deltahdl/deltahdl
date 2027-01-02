#include "simulator/assoc_element.h"

#include <cstdint>
#include <string>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_format_internal.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_string.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

bool IsPackedLayout(const StructTypeInfo& layout) {
  return layout.is_packed || layout.is_soft;
}

DataTypeKind AssocElementKindOf(const DataType& type, const SimContext& ctx) {
  return type.packed_dim_left != nullptr ? DataTypeKind::kLogic
                                         : DeclaredTypeKind(type, ctx);
}

DataTypeKind AssocConstantKindOf(const DataType& type, const SimContext& ctx) {
  return TakesItsRangeFromItsValue(type) ? DataTypeKind::kNamed
                                         : AssocElementKindOf(type, ctx);
}

ElementKind StoredKindOf(DataTypeKind kind, const StructTypeInfo* layout) {
  if (layout != nullptr ? IsPackedLayout(*layout) : IsIntegralType(kind))
    return ElementKind::kIntegral;
  if (IsRealMemberKind(kind)) return ElementKind::kReal;
  return kind == DataTypeKind::kString ? ElementKind::kString
                                       : ElementKind::kOther;
}

static ElementKind KindOfType(DataTypeKind kind, const DataType& type,
                              SimContext& ctx) {
  if (IsPackedAggregate(type)) return ElementKind::kIntegral;
  return StoredKindOf(kind, NamedLayout(type, ctx));
}

ElementKind DeclaredElementKind(const DataType& type, SimContext& ctx) {
  return KindOfType(AssocElementKindOf(type, ctx), type, ctx);
}

ElementKind ConstantElementKind(const DataType& type, SimContext& ctx) {
  return KindOfType(AssocConstantKindOf(type, ctx), type, ctx);
}

bool IntegralElementIs4State(const DataType& type, bool otherwise,
                             SimContext& ctx) {
  return DeclaredElementKind(type, ctx) == ElementKind::kIntegral
             ? DeclaredTypeIs4State(type, ctx)
             : otherwise;
}

bool ElementStartsAtX(const DataType& type, bool holds_handles,
                      SimContext& ctx) {
  const bool kLaidOutOrUnlisted =
      DeclaredTypeKind(type, ctx) == DataTypeKind::kNamed ||
      NamedLayout(type, ctx) != nullptr;
  return IntegralElementIs4State(type, kLaidOutOrUnlisted && !holds_handles,
                                 ctx);
}

void RecordAssocElementType(AssocArrayObject* aa, DataTypeKind kind,
                            const StructTypeInfo* layout) {
  aa->elem_type_kind = kind;
  aa->element_layout = layout;
  aa->element_kind = StoredKindOf(kind, layout);
}

void ShareAssocElementType(AssocArrayObject* to, const AssocArrayObject& from) {
  to->elem_width = from.elem_width;
  to->is_4state = from.is_4state;
  to->is_signed = from.is_signed;
  to->elem_type_kind = from.elem_type_kind;
  to->element_kind = from.element_kind;
  to->element_layout = from.element_layout;
  to->element_shape = from.element_shape;
}

static bool FillsTheElement(const StructTypeInfo& layout, uint32_t elem_width) {
  uint32_t members = 0;
  for (const StructFieldInfo& field : layout.fields) members += field.width;
  return !layout.is_union && members == elem_width;
}

const StructTypeInfo* AssocPatternLayout(const AssocArrayObject& aa) {
  const StructTypeInfo* layout = aa.element_layout;
  if (layout == nullptr || !IsPackedLayout(*layout)) return layout;
  return FillsTheElement(*layout, aa.elem_width) ? layout : nullptr;
}

const StructTypeInfo* LayoutOfWholeElement(const StructTypeInfo* layout,
                                           uint32_t elem_width) {
  const bool kIsPartOfElement = layout != nullptr && IsPackedLayout(*layout) &&
                                layout->total_width != elem_width;
  return kIsPartOfElement ? nullptr : layout;
}

Logic4Vec AssocStoredValue(const AssocArrayObject& aa, const Logic4Vec& value,
                           Arena& arena) {
  if (aa.element_kind == ElementKind::kOther) return OwnRhsWords(value, arena);
  if (aa.element_kind == ElementKind::kString)
    return StoredString(value, arena);
  const bool kRealElement = aa.element_kind == ElementKind::kReal;
  Logic4Vec stored = OwnRhsWords(
      ConvertRealForKnownLhs(value, kRealElement, aa.elem_width, arena), arena);
  if (!kRealElement && !aa.is_4state) CoerceTo2State(stored);
  return stored;
}

std::string AssocKeyText(const AssocArrayObject& aa, const Logic4Vec& index,
                         Arena& arena) {
  if (aa.is_string_key) return "\"" + AssocStringKey(index) + "\"";
  return FormatDecimalDigits(
      AssocIntKey(index, aa.is_wildcard, aa.index_width, aa.is_index_signed)
          .ToSignedVec(arena));
}

Logic4Vec AssocAllocValue(const AssocArrayObject* aa, Arena& arena) {
  const Logic4Vec* init = nullptr;
  if (aa->has_default) {
    init = &aa->default_value;
  } else if (aa->has_elem_init) {
    init = &aa->elem_init;
  }
  if (init == nullptr)
    return aa->is_4state ? MakeAllX(arena, aa->elem_width)
                         : MakeLogic4VecVal(arena, aa->elem_width, 0);
  if (init->is_real || init->width >= aa->elem_width)
    return OwnRhsWords(*init, arena);
  return ResizeToWidth(*init, aa->elem_width, arena);
}

static AssocArrayObject* AssocOfSelect(const Expr* sel, SimContext& ctx,
                                       Arena& arena,
                                       ClassObject** owner = nullptr) {
  if (sel->kind != ExprKind::kSelect) return nullptr;
  if (sel->index_end) return nullptr;
  return FindWrittenAssocArrayOfBase(sel->base, ctx, arena, owner);
}

Logic4Vec* AssocEntryForWrite(const Expr* sel, SimContext& ctx, Arena& arena) {
  auto* aa = AssocOfSelect(sel, ctx, arena);
  if (!aa) return nullptr;
  auto idx = EvalExpr(sel->index, ctx, arena);
  if (aa->is_string_key) {
    auto key = AssocStringKey(idx);
    auto it = aa->str_data.find(key);
    if (it == aa->str_data.end())
      it = aa->str_data.emplace(key, AssocAllocValue(aa, arena)).first;
    return &it->second;
  }
  if (HasUnknownBits(idx)) return nullptr;
  auto key =
      AssocIntKey(idx, aa->is_wildcard, aa->index_width, aa->is_index_signed);
  auto it = aa->int_data.find(key);
  if (it == aa->int_data.end())
    it = aa->int_data.emplace(key, AssocAllocValue(aa, arena)).first;
  return &it->second;
}

void AllocateAssocEntryForModify(const Expr* lhs, SimContext& ctx,
                                 Arena& arena) {
  AssocEntryForWrite(lhs, ctx, arena);
}

struct AssocMemberWindow {
  const Expr* select = nullptr;
  uint32_t bit_offset = 0;
  uint32_t width = 0;
  DataTypeKind kind = DataTypeKind::kImplicit;
};

static const Expr* MemberPathRoot(const Expr* expr, std::string& path) {
  if (expr->kind == ExprKind::kSelect) return expr;
  if (expr->kind != ExprKind::kMemberAccess) return nullptr;
  const Expr* root = MemberPathRoot(expr->lhs, path);
  if (root == nullptr) return nullptr;
  if (!path.empty()) path += '.';
  path += expr->rhs->text;
  return root;
}

static bool ResolveAssocMember(const Expr* expr, SimContext& ctx,
                               AssocMemberWindow& out) {
  if (!expr || expr->kind != ExprKind::kMemberAccess) return false;
  std::string path;
  const Expr* sel = MemberPathRoot(expr, path);
  if (sel == nullptr || !AssocOfSelect(sel, ctx, ctx.GetArena())) return false;
  if (sel->base->kind != ExprKind::kIdentifier) return false;
  const StructTypeInfo* info = StructLayoutOfName(sel->base->text, ctx);
  if (!info) return false;
  out.select = sel;
  return ResolveStructFieldPath(info, path, &out.bit_offset, &out.width,
                                &out.kind);
}

bool TryWriteAssocMemberField(const Expr* lhs, const Logic4Vec& rhs_val,
                              SimContext& ctx, Arena& arena) {
  AssocMemberWindow member;
  if (!ResolveAssocMember(lhs, ctx, member)) return false;
  auto* entry = AssocEntryForWrite(member.select, ctx, arena);
  if (!entry) return true;
  DepositBitField(*entry, member.bit_offset,
                  MemberStoreBits(rhs_val, member.kind, member.width, arena),
                  member.width);
  NotifyOwningVar(ctx, member.select->base->text);
  return true;
}

static void WriteElementPart(Variable& elem, const Expr* lhs,
                             const Logic4Vec& rhs_val, SimContext& ctx,
                             Arena& arena) {
  if (!elem.is_string) {
    WriteBitSelect(&elem, lhs, rhs_val, ctx, arena);
    return;
  }
  const Logic4Vec kAt = EvalExpr(lhs->index, ctx, arena);
  if (HasUnknownBits(kAt)) return;
  StringWriteByte(&elem, static_cast<uint32_t>(kAt.ToUint64()),
                  CharacterStoredBy(rhs_val, arena), arena);
}

bool TryWriteAssocElementBits(const Expr* lhs, const Logic4Vec& rhs_val,
                              SimContext& ctx, Arena& arena) {
  ClassObject* owner = nullptr;
  auto* aa = AssocOfSelect(lhs->base, ctx, arena, &owner);
  if (!aa) return false;
  auto* entry = AssocEntryForWrite(lhs->base, ctx, arena);
  if (!entry) return true;
  Variable elem;
  elem.value = *entry;
  elem.is_4state = aa->is_4state;
  elem.is_signed = aa->is_signed;
  elem.is_string = aa->element_kind == ElementKind::kString;
  elem.packed_elem_width = aa->element_shape->packed_elem_width;
  elem.has_packed_range = aa->element_shape->has_packed_range;
  elem.packed_range = aa->element_shape->packed_range;
  WriteElementPart(elem, lhs, rhs_val, ctx, arena);
  *entry = elem.value;
  AnnounceAssocChange({.base = lhs->base->base, .array = aa, .owner = owner},
                      ctx);
  return true;
}

}  // namespace delta
