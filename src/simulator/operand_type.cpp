#include "simulator/operand_type.h"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/system_function_types.h"
#include "elaborator/typename_writer.h"
#include "elaborator/value_kind.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_function_args_scoped.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/select_width.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct NamedOperand {
  OperandType element = {};
  size_t unpacked = 0;
  bool has_typed_parts = false;
};

ValueKind KindOfStored(ElementKind kind) {
  switch (kind) {
    case ElementKind::kIntegral:
      return ValueKind::kIntegral;
    case ElementKind::kReal:
      return ValueKind::kReal;
    case ElementKind::kString:
      return ValueKind::kString;
    default:
      return ValueKind::kUnknown;
  }
}

template <typename Container>
NamedOperand HeldElement(const Container& held, size_t unpacked) {
  return {.element = {.kind = KindOfStored(held.element_kind),
                      .type = {held.elem_width, held.is_signed, held.is_4state,
                               true}},
          .unpacked = unpacked,
          .has_typed_parts = held.element_shape != nullptr &&
                             held.element_shape->signed_elem_depth.has_value()};
}

ValueKind KindOfVariable(const Variable& var) {
  if (var.is_string) return ValueKind::kString;
  return var.is_real ? ValueKind::kReal : ValueKind::kIntegral;
}

NamedOperand VariableOperand(const Variable& var) {
  return {.element = {.kind = KindOfVariable(var),
                      .type = {var.value.width, var.is_signed, var.is_4state,
                               true}},
          .unpacked = 0,
          .has_typed_parts = var.signed_elem_depth.has_value()};
}

NamedOperand ObjectOperand(const std::string& name, SimContext& ctx) {
  const std::optional<size_t> kUnpacked = UnpackedDimsNamed(name, ctx);
  if (!kUnpacked) return {};
  if (const QueueObject* q = ctx.FindQueue(name))
    return HeldElement(*q, *kUnpacked);
  if (const AssocArrayObject* aa = ctx.FindAssocArray(name)) {
    while (aa->element_assoc != nullptr) aa = aa->element_assoc;
    return HeldElement(*aa, *kUnpacked);
  }
  if (const ArrayInfo* array = ctx.FindArrayInfo(name)) {
    NamedOperand first =
        ObjectOperand(name + ArrayElementSuffixAt(*array, 0), ctx);
    first.unpacked = *kUnpacked;
    return first;
  }
  const Variable* var = ctx.FindVariable(name);
  return var != nullptr ? VariableOperand(*var) : NamedOperand{};
}

const DataType* MethodResult(const ClassTypeInfo* cls, std::string_view name) {
  const std::string kName(name);
  for (; cls != nullptr; cls = cls->parent) {
    auto method = cls->methods.find(kName);
    if (method != cls->methods.end()) return &method->second->return_type;
  }
  return nullptr;
}

NamedOperand MethodOperand(const ClassTypeInfo* cls, std::string_view name,
                           SimContext& ctx) {
  const DataType* result = MethodResult(cls, name);
  if (result == nullptr) return {};
  return {.element = {.kind = KindOfStored(DeclaredElementKind(*result, ctx)),
                      .type = {DeclaredTypeWidth(*result, ctx),
                               DeclaredTypeIsSigned(*result, ctx),
                               DeclaredTypeIs4State(*result, ctx), true}},
          .unpacked = 0,
          .has_typed_parts = false};
}

NamedOperand ParameterOperand(const ClassTypeInfo* cls, std::string_view name,
                              SimContext& ctx) {
  const DataType& type = *ClassNameType(cls, name);
  return {.element = {.kind = KindOfStored(DeclaredElementKind(type, ctx)),
                      .type = {}},
          .unpacked = 0,
          .has_typed_parts = false};
}

NamedOperand PropertyOperand(const ClassTypeInfo* cls, const ClassObject* self,
                             std::string_view name, SimContext& ctx) {
  const ClassTypeInfo::PropertyInfo* prop = cls->FindProperty(name);
  if (prop == nullptr) return MethodOperand(cls, name, ctx);
  const ClassTypeInfo* owner = cls;
  while (!owner->DeclaresProperty(name)) owner = owner->parent;
  if (owner->decl == nullptr) return {};
  const ClassMember* member = OwnPropertyDecl(owner, name);
  if (member == nullptr) return ParameterOperand(owner, name, ctx);
  if (self == nullptr &&
      !TypeParamNamedBy(owner->decl, member->data_type.type_name).empty())
    return {};
  const DataType* bound =
      self != nullptr ? self->BoundPropertyType(prop) : nullptr;
  if (bound != nullptr) prop = self->BoundProperty(prop);
  const DataType& type = ClassDeclaredType(
      bound != nullptr ? *bound : member->data_type, owner, ctx);
  return {.element = {.kind = KindOfStored(DeclaredElementKind(type, ctx)),
                      .type = {prop->width, prop->is_signed, prop->is_4state,
                               true}},
          .unpacked = PropertyUnpackedDims(member, owner, ctx).size(),
          .has_typed_parts = type.kind == DataTypeKind::kNamed &&
                             type.packed_dim_left != nullptr};
}

NamedOperand MemberOperand(const StructFieldInfo& field, SimContext& ctx) {
  const bool kSizedAtRun = field.is_dynamic || field.is_assoc;
  return {
      .element =
          {.kind = KindOfStored(StoredKindOf(field.type_kind, field.nested)),
           .type = {kSizedAtRun ? field.dyn_elem_width
                                : field.width / MemberLeafCount(field, 0),
                    field.is_signed, !MemberIsTwoState(field, ctx), true}},
      .unpacked = kSizedAtRun ? 1 : field.elem_dims.size(),
      .has_typed_parts =
          !field.type_name.empty() && !field.packed_dims.empty()};
}

NamedOperand BareClassMember(std::string_view name, SimContext& ctx) {
  const ClassObject* self = ctx.CurrentThis();
  const ClassTypeInfo* cls = ctx.CurrentMethodClass();
  if (cls == nullptr) return PropertyOperand(self->type, self, name, ctx);
  const ClassTypeInfo* owner = cls->StaticPropertyOwner(name);
  return PropertyOperand(owner != nullptr ? owner : cls, self, name, ctx);
}

const ClassTypeInfo* ClassHolding(const Expr* access, SimContext& ctx) {
  return access->is_scope_resolution ? ClassNamedByScope(access->lhs, ctx)
                                     : DeclaredClassOfHandle(access->lhs, ctx);
}

NamedOperand AccessedOperand(const Expr* access, SimContext& ctx) {
  if (const ClassTypeInfo* cls = ClassHolding(access, ctx)) {
    const ClassObject* self =
        NamesTheRunningObject(access->lhs) ? ctx.CurrentThis() : nullptr;
    return PropertyOperand(cls, self, access->rhs->text, ctx);
  }
  if (const StructFieldInfo* field = ResolveStructMember(access, ctx))
    return MemberOperand(*field, ctx);
  Arena& arena = ctx.GetArena();
  NamedOperand named =
      ObjectOperand(std::string(ArrayRootKey(access, arena)), ctx);
  if (named.element.type.known) return named;
  const Variable* var = FindMemberAccessVariable(access, ctx, arena);
  return var != nullptr ? VariableOperand(*var) : NamedOperand{};
}

NamedOperand OperandNamedBy(const Expr* root, SimContext& ctx) {
  if (root->kind == ExprKind::kMemberAccess) return AccessedOperand(root, ctx);
  if (root->kind != ExprKind::kIdentifier) return {};
  return StartsAtAClassMember(root, ctx)
             ? BareClassMember(root->text, ctx)
             : ObjectOperand(IdentifierLookupKey(root), ctx);
}

OperandType PartOfElement(const NamedOperand& named, bool is_range) {
  if (named.element.kind == ValueKind::kString)
    return {.kind = ValueKind::kIntegral, .type = {8, true, false, true}};
  if (named.element.kind != ValueKind::kIntegral) return {};
  if (named.has_typed_parts && !is_range) return {};
  return {.kind = ValueKind::kIntegral,
          .type = {0, false, named.element.type.four_state, true}};
}

OperandType ElementTypeOfHeld(const Expr* held, SimContext& ctx) {
  size_t selects = 1;
  for (; held->kind == ExprKind::kSelect; held = held->base) ++selects;
  const NamedOperand kNamed = OperandNamedBy(held, ctx);
  return selects == kNamed.unpacked ? kNamed.element : OperandType{};
}

ValueKind KindOfMethod(const Expr& access, SimContext& ctx) {
  if (access.is_scope_resolution) return ValueKind::kUnknown;
  const std::string_view kMethod = access.rhs->text;
  if (kMethod == "pop_front" || kMethod == "pop_back")
    return ElementTypeOfHeld(access.lhs, ctx).kind;
  if (kMethod == "name") {
    return EnumTypeOfExpr(access.lhs, ctx, ctx.GetArena()) != nullptr
               ? ValueKind::kString
               : ValueKind::kUnknown;
  }
  return SimSelfKind(access.lhs, ctx) == ValueKind::kString
             ? KindOfStringMethod(kMethod)
             : ValueKind::kUnknown;
}

ValueKind KindOfCall(const Expr& call, SimContext& ctx) {
  if (const DataType* result = DeclaredCallResult(&call, ctx))
    return KindOfStored(DeclaredElementKind(*result, ctx));
  return call.lhs != nullptr && call.lhs->kind == ExprKind::kMemberAccess
             ? KindOfMethod(*call.lhs, ctx)
             : ValueKind::kUnknown;
}

ValueKind KindOfSystemCall(std::string_view name) {
  if (name == "$sformatf") return ValueKind::kString;
  return std::ranges::find(kRealSystemFunctions, name) !=
                 kRealSystemFunctions.end()
             ? ValueKind::kReal
             : ValueKind::kUnknown;
}

ValueKind KindOfConditional(const Expr& expr, SimContext& ctx) {
  const ValueKind kFirst = SimSelfKind(expr.true_expr, ctx);
  return kFirst == ValueKind::kString || kFirst == ValueKind::kReal
             ? kFirst
             : SimSelfKind(expr.false_expr, ctx);
}

ValueKind KindOfReplication(const Expr& expr, SimContext& ctx) {
  const bool kText =
      std::ranges::any_of(expr.elements, [&ctx](const Expr* element) {
        return SimSelfKind(element, ctx) == ValueKind::kString;
      });
  return kText ? ValueKind::kString : ValueKind::kIntegral;
}

ValueKind KindOfAccess(const Expr& access, SimContext& ctx) {
  const ValueKind kDeclared = DeclaredOperandType(&access, ctx).kind;
  return kDeclared != ValueKind::kUnknown ? kDeclared
                                          : KindOfMethod(access, ctx);
}

ValueKind KindOfLeaf(const Expr& leaf, SimContext& ctx) {
  switch (leaf.kind) {
    case ExprKind::kTimeLiteral:
      return ValueKind::kReal;
    case ExprKind::kIdentifier:
    case ExprKind::kSelect:
      return DeclaredOperandType(&leaf, ctx).kind;
    case ExprKind::kMemberAccess:
      return KindOfAccess(leaf, ctx);
    case ExprKind::kCall:
      return KindOfCall(leaf, ctx);
    case ExprKind::kSystemCall:
      return KindOfSystemCall(leaf.callee);
    case ExprKind::kCast:
      return KindOfTypeKind(ctx.FindTypeKind(CastTypeKey(&leaf, ctx)));
    case ExprKind::kTernary:
      return KindOfConditional(leaf, ctx);
    case ExprKind::kReplicate:
      return KindOfReplication(leaf, ctx);
    case ExprKind::kMinTypMax:
    case ExprKind::kPostfixUnary:
      return SimSelfKind(TypedOperand(&leaf, ctx), ctx);
    default:
      return ValueKind::kUnknown;
  }
}

}  // namespace

OperandType DeclaredOperandType(const Expr* operand, SimContext& ctx) {
  size_t selects = 0;
  const Expr* root = operand;
  for (; root->kind == ExprKind::kSelect; root = root->base) ++selects;
  const NamedOperand kNamed = OperandNamedBy(root, ctx);
  const bool kRange = operand->index_end != nullptr;
  if (selects > kNamed.unpacked) return PartOfElement(kNamed, kRange);
  return selects == kNamed.unpacked && !kRange ? kNamed.element : OperandType{};
}

const DataType* DeclaredCallResult(const Expr* call, SimContext& ctx) {
  const Expr* callee = call->lhs;
  if (callee == nullptr) return nullptr;
  if (const ModuleItem* func =
          FindSubroutineTarget(call, ctx, ctx.GetArena()).func)
    return &func->return_type;
  return callee->kind == ExprKind::kMemberAccess
             ? MethodResult(ClassHolding(callee, ctx), callee->rhs->text)
             : MethodResult(ctx.CurrentMethodClass(), callee->text);
}

const Expr* TypedOperand(const Expr* expr, SimContext& ctx) {
  if (expr->kind == ExprKind::kPostfixUnary) return expr->lhs;
  const DelayMode kMode = ctx.GetDelayMode();
  if (kMode == DelayMode::kMin) return expr->lhs;
  return kMode == DelayMode::kMax ? expr->rhs : expr->condition;
}

ValueKind SimSelfKind(const Expr* expr, SimContext& ctx) {
  return KindOfOperands(
      expr, [&ctx](const Expr& leaf) { return KindOfLeaf(leaf, ctx); });
}

}  // namespace delta
