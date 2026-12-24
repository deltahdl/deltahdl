#include "simulator/operand_type.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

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
#include "simulator/declared_class_key.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_internal.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_function_args_scoped.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/evaluation_internal.h"
#include "simulator/select_width.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/subarray_placement.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct OperandSource {
  const QueueObject* queue = nullptr;
  const ArrayInfo* array = nullptr;
  const ClassTypeInfo::PropertyInfo* prop = nullptr;
  const StructFieldInfo* field = nullptr;
  const DataType* type = nullptr;
  const StructTypeInfo* layout = nullptr;
  std::vector<uint32_t> sizes = {};
  size_t assoc_dims = 0;
};

struct NamedOperand {
  OperandType element = {};
  size_t unpacked = 0;
  bool has_typed_parts = false;
  OperandSource source = {};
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
                             held.element_shape->signed_elem_depth.has_value(),
          .source = {}};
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
          .has_typed_parts = var.signed_elem_depth.has_value(),
          .source = {}};
}

NamedOperand ObjectOperand(const std::string& name, SimContext& ctx) {
  const std::optional<size_t> kUnpacked = UnpackedDimsNamed(name, ctx);
  if (!kUnpacked) return {};
  if (const QueueObject* q = ctx.FindQueue(name)) {
    NamedOperand held = HeldElement(*q, *kUnpacked);
    held.source.queue = q;
    return held;
  }
  if (const AssocArrayObject* aa = ctx.FindAssocArray(name)) {
    size_t levels = 1;
    for (; aa->element_assoc != nullptr; aa = aa->element_assoc) ++levels;
    NamedOperand held = HeldElement(*aa, *kUnpacked);
    held.source.assoc_dims = levels;
    return held;
  }
  if (const ArrayInfo* array = ctx.FindArrayInfo(name)) {
    NamedOperand first =
        ObjectOperand(name + ArrayElementSuffixAt(*array, 0), ctx);
    first.unpacked = *kUnpacked;
    first.source.array = array;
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

NamedOperand DeclaredOperand(const DataType& type, size_t unpacked,
                             SimContext& ctx) {
  const bool kHandles = !DeclaredClassKey(type, ctx, ctx.GetArena()).empty();
  NamedOperand declared = {
      .element = {.kind = KindOfStored(DeclaredElementKind(type, ctx)),
                  .type = {DeclaredTypeWidth(type, ctx),
                           DeclaredTypeIsSigned(type, ctx),
                           ElementStartsAtX(type, kHandles, ctx), true}},
      .unpacked = unpacked,
      .has_typed_parts = false,
      .source = {}};
  declared.source.type = &type;
  return declared;
}

NamedOperand MethodOperand(const ClassTypeInfo* cls, std::string_view name,
                           SimContext& ctx) {
  const DataType* result = MethodResult(cls, name);
  return result != nullptr ? DeclaredOperand(*result, 0, ctx) : NamedOperand{};
}

NamedOperand ParameterOperand(const ClassTypeInfo* cls, std::string_view name,
                              SimContext& ctx) {
  const DataType& type = *ClassNameType(cls, name);
  return {.element = {.kind = KindOfStored(DeclaredElementKind(type, ctx)),
                      .type = {}},
          .unpacked = 0,
          .has_typed_parts = false,
          .source = {}};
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
  const std::vector<Expr*> kDims = PropertyUnpackedDims(member, owner, ctx);
  const size_t kAssocDims = LeadingAssocDims(kDims, owner->decl, ctx);
  if (self == nullptr &&
      !TypeParamNamedBy(owner->decl, member->data_type.type_name).empty()) {
    NamedOperand unbound;
    unbound.unpacked = kDims.size();
    unbound.source.prop = prop;
    unbound.source.assoc_dims = kAssocDims;
    return unbound;
  }
  const DataType* bound =
      self != nullptr ? self->BoundPropertyType(prop) : nullptr;
  if (bound != nullptr) prop = self->BoundProperty(prop);
  const DataType& type = ClassDeclaredType(
      bound != nullptr ? *bound : member->data_type, owner, ctx);
  NamedOperand named = {
      .element = {.kind = KindOfStored(DeclaredElementKind(type, ctx)),
                  .type = {prop->width, prop->is_signed, prop->is_4state,
                           true}},
      .unpacked = kDims.size(),
      .has_typed_parts =
          type.kind == DataTypeKind::kNamed && type.packed_dim_left != nullptr,
      .source = {}};
  named.source.prop = prop;
  named.source.type = &type;
  named.source.assoc_dims = kAssocDims;
  return named;
}

NamedOperand MemberOperand(const StructFieldInfo& field, SimContext& ctx) {
  const bool kSizedAtRun = field.is_dynamic || field.is_assoc;
  NamedOperand named = {
      .element =
          {.kind = KindOfStored(StoredKindOf(field.type_kind, field.nested)),
           .type = {kSizedAtRun ? field.dyn_elem_width
                                : field.width / MemberLeafCount(field, 0),
                    field.is_signed, !MemberIsTwoState(field, ctx), true}},
      .unpacked = kSizedAtRun ? 1 : field.elem_dims.size(),
      .has_typed_parts = !field.type_name.empty() && !field.packed_dims.empty(),
      .source = {}};
  named.source.field = &field;
  named.source.assoc_dims = field.is_assoc ? 1 : 0;
  return named;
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

constexpr OperandType kIndexElement = {
    .kind = ValueKind::kIntegral,
    .type = {
        .width = 32, .is_signed = true, .four_state = false, .known = true}};

bool PicksElements(std::string_view method) {
  return method == "find" || method == "find_first" || method == "find_last" ||
         method == "min" || method == "max" || method == "unique";
}

bool PicksIndexes(std::string_view method) {
  return method == "find_index" || method == "find_first_index" ||
         method == "find_last_index" || method == "unique_index";
}

void DeclareIterator(const Expr* array, const ArrayOperand& receiver,
                     std::string_view name, SimContext& ctx) {
  const ClassTypeInfo* handles = DeclaredClassOfHandle(array, ctx);
  const OperandType& element = receiver.element;
  Variable* item =
      ctx.CreateLocalVariable(name, element.type.width, element.type.is_signed);
  item->is_4state = element.type.four_state;
  item->is_real = element.kind == ValueKind::kReal;
  item->is_string = element.kind == ValueKind::kString;
  if (receiver.dims > 1) {
    ArrayInfo row;
    row.dim_sizes.assign(receiver.dims - 1, 1);
    ctx.RegisterArrayInScope(name, row);
    ctx.BindLocalVariable(*ctx.GetArena().Create<std::string>(
                              std::string(name) + ArrayElementSuffixAt(row, 0)),
                          item);
  }
  ctx.RecordLocalLayout(name, receiver.layout);
  if (handles != nullptr) ctx.RecordLocalClassType(name, handles->name);
}

OperandType MappedElement(const Expr* array, const ArrayOperand& receiver,
                          const Expr& call, SimContext& ctx) {
  const IterNames kNames = ExtractIterNames(&call);
  ctx.PushScope();
  DeclareIterator(array, receiver, kNames.iter_name, ctx);
  ctx.CreateLocalVariable(kNames.idx_var_name, kIndexElement.type.width)
      ->is_4state = false;
  const OperandType kMapped = {
      .kind = SimSelfKind(call.with_expr, ctx),
      .type = {.width = 0,
               .is_signed = false,
               .four_state = SimSelf4State(call.with_expr, ctx),
               .known = true}};
  ctx.PopScope();
  return kMapped;
}

NamedOperand ArrayMethodOperand(const Expr& access, const Expr& call,
                                SimContext& ctx) {
  if (access.is_scope_resolution) return {};
  const ArrayOperand kReceiver = ArrayOperandOf(access.lhs, ctx);
  if (kReceiver.dims == 0) return {};
  const std::string_view kMethod = access.rhs->text;
  const bool kPops = PopsAnElement(kMethod);
  NamedOperand result;
  if (kPops || PicksElements(kMethod)) {
    result.unpacked = kReceiver.dims - (kPops ? 1 : 0);
    result.element = kReceiver.element;
    result.source.layout = kReceiver.layout;
    result.source.sizes = kReceiver.sizes;
    if (kPops && !result.source.sizes.empty())
      result.source.sizes.erase(result.source.sizes.begin());
  } else if (PicksIndexes(kMethod)) {
    result.unpacked = 1;
    result.element = kIndexElement;
  } else if (kMethod == "map" && call.with_expr != nullptr) {
    result.unpacked = 1;
    result.element = MappedElement(access.lhs, kReceiver, call, ctx);
    result.source.assoc_dims = kReceiver.is_assoc ? 1 : 0;
  }
  return result;
}

template <typename Dims>
NamedOperand DeclaredArray(const DataType& element, const Dims& dims,
                           SimContext& ctx) {
  NamedOperand named = DeclaredOperand(element, dims.size(), ctx);
  named.source.sizes.assign(dims.size(), 0);
  for (size_t d = 1; d < dims.size(); ++d) {
    if (const auto kFixed = FixedDimOf(dims[d], ctx, ctx.GetArena()))
      named.source.sizes[d] = kFixed->size;
  }
  named.source.assoc_dims = LeadingAssocDims(dims, nullptr, ctx);
  return named;
}

NamedOperand CalledOperand(const Expr& call, SimContext& ctx) {
  const ModuleItem* func = CalledSubroutine(&call, ctx, ctx.GetArena());
  if (func != nullptr) {
    return func->return_array_dims.empty()
               ? NamedOperand{}
               : DeclaredArray(func->return_array_elem_type,
                               func->return_array_dims, ctx);
  }
  return call.lhs != nullptr && call.lhs->kind == ExprKind::kMemberAccess
             ? ArrayMethodOperand(*call.lhs, call, ctx)
             : NamedOperand{};
}

NamedOperand CastOperand(const Expr& cast, SimContext& ctx) {
  const ArrayTypedefType kType =
      ArrayTypedefTypeOf(CastTypeKey(&cast, ctx), ctx);
  return kType.element != nullptr
             ? DeclaredArray(*kType.element, kType.dims, ctx)
             : NamedOperand{};
}

NamedOperand RootOperand(const Expr* root, SimContext& ctx) {
  if (root->kind == ExprKind::kCall) return CalledOperand(*root, ctx);
  if (root->kind == ExprKind::kCast) return CastOperand(*root, ctx);
  NamedOperand named = OperandNamedBy(root, ctx);
  if (root->kind != ExprKind::kMemberAccess || named.unpacked > 0 ||
      named.element.type.known)
    return named;
  return ArrayMethodOperand(*root, *root, ctx);
}

std::vector<uint32_t> SizesOf(const OperandSource& source) {
  if (source.prop != nullptr) return source.prop->dim_sizes;
  std::vector<uint32_t> sizes = source.sizes;
  if (source.array != nullptr) {
    for (const FixedDimShape& dim : ArrayInfoDims(*source.array))
      sizes.push_back(dim.size);
  } else if (source.field != nullptr) {
    for (size_t d = 0; d < source.field->elem_dims.size(); ++d) {
      sizes.push_back(MemberLeafCount(*source.field, d) /
                      MemberLeafCount(*source.field, d + 1));
    }
  } else if (source.queue != nullptr) {
    sizes = {0, source.queue->element_array_size};
    for (const FixedDimShape& dim : source.queue->element_inner_dims)
      sizes.push_back(dim.size);
  }
  return sizes;
}

const StructTypeInfo* LayoutOf(const OperandSource& source, const Expr* root,
                               SimContext& ctx) {
  if (source.layout != nullptr) return source.layout;
  if (source.type != nullptr) return DeclaredTypeLayout(*source.type, ctx);
  if (source.field != nullptr) return source.field->nested;
  return StructLayoutOfName(ArrayRootKey(root, ctx.GetArena()), ctx);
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

ArrayOperand ArrayOperandOf(const Expr* operand, SimContext& ctx) {
  if (operand->kind == ExprKind::kTernary) {
    const ArrayOperand kFirst = ArrayOperandOf(operand->true_expr, ctx);
    return kFirst.dims > 0 ? kFirst : ArrayOperandOf(operand->false_expr, ctx);
  }
  size_t selects = 0;
  const Expr* root = operand;
  for (; root->kind == ExprKind::kSelect; root = root->base) ++selects;
  if (selects > 0 && operand->index_end != nullptr) --selects;
  const NamedOperand kRoot = RootOperand(root, ctx);
  if (kRoot.unpacked <= selects) return {};
  std::vector<uint32_t> sizes = SizesOf(kRoot.source);
  sizes.erase(sizes.begin(),
              sizes.begin() +
                  static_cast<std::ptrdiff_t>(std::min(selects, sizes.size())));
  return {.dims = kRoot.unpacked - selects,
          .element = kRoot.element,
          .sizes = std::move(sizes),
          .layout = LayoutOf(kRoot.source, root, ctx),
          .is_assoc = selects < kRoot.source.assoc_dims};
}

size_t LeavesOfElement(const ArrayOperand& array) {
  size_t leaves = 1;
  for (size_t d = 1; d < array.sizes.size(); ++d)
    leaves *= std::max(array.sizes[d], 1U);
  return leaves;
}

bool StartsAtCall(const Expr* operand) {
  while (operand->kind == ExprKind::kSelect) operand = operand->base;
  return operand->kind == ExprKind::kCall;
}

bool PopsAnElement(std::string_view method) {
  return method == "pop_front" || method == "pop_back";
}

bool GivesElementsOfReceiver(std::string_view method) {
  return PopsAnElement(method) || PicksElements(method);
}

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
