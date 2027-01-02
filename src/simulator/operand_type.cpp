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
#include "common/packed_range.h"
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
#include "simulator/staged_packed_dims.h"
#include "simulator/statement_assign.h"
#include "simulator/subarray_placement.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct OperandSource {
  const QueueObject* queue = nullptr;
  const AssocArrayObject* assoc = nullptr;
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
                               true},
                      .parts = {.var = held.element_shape,
                                .field = nullptr,
                                .type = nullptr,
                                .scope = {}}},
          .unpacked = unpacked,
          .source = {}};
}

ValueKind KindOfVariable(const Variable& var) {
  if (var.is_string) return ValueKind::kString;
  return var.is_real ? ValueKind::kReal : ValueKind::kIntegral;
}

NamedOperand VariableOperand(const Variable& var) {
  return {
      .element = {.kind = KindOfVariable(var),
                  .type = {var.value.width, var.is_signed, var.is_4state, true},
                  .parts = {.var = &var,
                            .field = nullptr,
                            .type = nullptr,
                            .scope = {}}},
      .unpacked = 0,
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
    held.source.assoc = aa;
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
  InstanceMethodInfo found;
  return FindMethodAlong(cls, name, found) ? &found.method->return_type
                                           : nullptr;
}

const DataType* ElementTypeSeenFrom(const DataType* written,
                                    const TypeScope& scope, SimContext& ctx) {
  if (scope.cls == nullptr && scope.package.empty()) return written;
  const DataType& followed = TypeSeenFrom(*written, scope, ctx);
  return followed.struct_members.empty() ? &followed : written;
}

bool StacksANamedType(const DataType& type) {
  return type.kind == DataTypeKind::kNamed && type.packed_dim_left != nullptr;
}

NamedOperand DeclaredOperand(const DataType& written, size_t unpacked,
                             const TypeScope& scope, SimContext& ctx) {
  const DataType& type = *ElementTypeSeenFrom(&written, scope, ctx);
  const bool kHandles = !DeclaredClassKey(type, ctx, ctx.GetArena()).empty();
  NamedOperand declared = {
      .element = {.kind = KindOfStored(DeclaredElementKind(type, ctx)),
                  .type = {DeclaredTypeWidth(type, ctx),
                           !StacksANamedType(type) &&
                               DeclaredTypeIsSigned(type, ctx),
                           ElementStartsAtX(type, kHandles, ctx), true},
                  .parts = {.var = nullptr,
                            .field = nullptr,
                            .type = &written,
                            .scope = scope}},
      .unpacked = unpacked,
      .source = {}};
  declared.source.type = &type;
  return declared;
}

NamedOperand MethodOperand(const ClassTypeInfo* cls, std::string_view name,
                           SimContext& ctx) {
  InstanceMethodInfo found;
  return FindMethodAlong(cls, name, found)
             ? DeclaredOperand(found.method->return_type, 0,
                               TypeScopeOf(found.owner), ctx)
             : NamedOperand{};
}

NamedOperand ParameterOperand(const ClassTypeInfo* cls, std::string_view name,
                              SimContext& ctx) {
  const DataType& type = *ClassNameType(cls, name);
  return {.element = {.kind = KindOfStored(DeclaredElementKind(type, ctx)),
                      .type = {},
                      .parts = {.var = nullptr,
                                .field = nullptr,
                                .type = &type,
                                .scope = TypeScopeOf(cls)}},
          .unpacked = 0,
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
  const size_t kAssocDims = LeadingAssocDims(kDims, owner, ctx);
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
  const DataType& written = bound != nullptr ? *bound : member->data_type;
  const DataType& type = ClassDeclaredType(written, owner, ctx);
  NamedOperand named = {
      .element = {.kind = KindOfStored(DeclaredElementKind(type, ctx)),
                  .type = {prop->width, prop->is_signed, prop->is_4state, true},
                  .parts = {.var = nullptr,
                            .field = nullptr,
                            .type = &written,
                            .scope = TypeScopeOf(owner)}},
      .unpacked = kDims.size(),
      .source = {}};
  named.source.prop = prop;
  named.source.type = &type;
  named.source.assoc_dims = kAssocDims;
  return named;
}

ElementKind StoredKindOfMember(const StructFieldInfo& field,
                               const SimContext& ctx) {
  return field.packed_dims.empty()
             ? StoredKindOf(MemberTypeKind(field, ctx), field.nested)
             : ElementKind::kIntegral;
}

NamedOperand MemberOperand(const StructFieldInfo& field, SimContext& ctx) {
  const bool kSizedAtRun = field.is_dynamic || field.is_assoc;
  NamedOperand named = {
      .element = {.kind = KindOfStored(StoredKindOfMember(field, ctx)),
                  .type = {kSizedAtRun
                               ? field.dyn_elem_width
                               : field.width / MemberLeafCount(field, 0),
                           field.is_signed, !MemberIsTwoState(field, ctx),
                           true},
                  .parts = {.var = nullptr,
                            .field = &field,
                            .type = nullptr,
                            .scope = {}}},
      .unpacked = kSizedAtRun ? 1 : field.elem_dims.size(),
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
  if (const StructFieldInfo* field = NamedStructMember(access, ctx))
    return MemberOperand(*field, ctx);
  Arena& arena = ctx.GetArena();
  NamedOperand named =
      ObjectOperand(std::string(ArrayRootKey(access, arena)), ctx);
  if (named.element.type.known) return named;
  const Variable* var = FindMemberAccessVariable(access, ctx, arena);
  return var != nullptr ? VariableOperand(*var) : NamedOperand{};
}

constexpr OperandType kIndexElement = {.kind = ValueKind::kIntegral,
                                       .type = {.width = 32,
                                                .is_signed = true,
                                                .four_state = false,
                                                .known = true},
                                       .parts = {}};

constexpr OperandType kTriggeredState = {.kind = ValueKind::kIntegral,
                                         .type = {.width = 1,
                                                  .is_signed = false,
                                                  .four_state = false,
                                                  .known = true},
                                         .parts = {}};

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
    const size_t kInner = receiver.dims - 1;
    row.dim_sizes.assign(kInner, 1);
    row.dim_los.assign(kInner, 0);
    row.dim_descending.assign(kInner, false);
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
      .type = {.width = SimSelfWidth(call.with_expr, ctx),
               .is_signed = SimSelfSigned(call.with_expr, ctx),
               .four_state = SimSelf4State(call.with_expr, ctx),
               .known = true},
      .parts = {}};
  ctx.PopScope();
  return kMapped;
}

OperandType ValueMethodResult(const Expr& access, SimContext& ctx) {
  const std::string_view kMethod = access.rhs->text;
  if (kMethod == "triggered") return kTriggeredState;
  if (!ReturnsTheEnumType(kMethod)) return {};
  OperandType value = DeclaredOperandType(access.lhs, ctx);
  value.parts = {};
  return value;
}

OperandType ReducedElement(const Expr& access, const ArrayOperand& receiver,
                           const Expr& call, SimContext& ctx) {
  return call.with_expr != nullptr
             ? MappedElement(access.lhs, receiver, call, ctx)
             : receiver.element;
}

NamedOperand BuiltInMethodOperand(const Expr& access, const Expr& call,
                                  SimContext& ctx) {
  if (access.is_scope_resolution) return {};
  const ArrayOperand kReceiver = ArrayOperandOf(access.lhs, ctx);
  if (kReceiver.dims == 0) {
    return {
        .element = ValueMethodResult(access, ctx), .unpacked = 0, .source = {}};
  }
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
  } else if (IsReductionMethod(kMethod)) {
    result.element = ReducedElement(access, kReceiver, call, ctx);
  }
  return result;
}

template <typename Dims>
NamedOperand DeclaredArray(const DataType& element, const Dims& dims,
                           const TypeScope& scope, SimContext& ctx) {
  NamedOperand named = DeclaredOperand(element, dims.size(), scope, ctx);
  named.source.sizes.assign(dims.size(), 0);
  for (size_t d = 1; d < dims.size(); ++d) {
    if (const auto kFixed = FixedDimOf(dims[d], ctx, ctx.GetArena()))
      named.source.sizes[d] = kFixed->size;
  }
  named.source.assoc_dims = LeadingAssocDims(dims, nullptr, ctx);
  return named;
}

NamedOperand CalledOperand(const Expr& call, SimContext& ctx) {
  const CalledFunction kCalled = CalledFunctionOf(&call, ctx, ctx.GetArena());
  if (const ModuleItem* func = kCalled.func) {
    const TypeScope kScope =
        kCalled.owner != nullptr
            ? TypeScopeOf(kCalled.owner)
            : TypeScope{.cls = nullptr, .package = ctx.SubroutinePackage(func)};
    return func->return_array_dims.empty()
               ? DeclaredOperand(func->return_type, 0, kScope, ctx)
               : DeclaredArray(func->return_array_elem_type,
                               func->return_array_dims, kScope, ctx);
  }
  return SelectsNamedMember(call.lhs)
             ? BuiltInMethodOperand(*call.lhs, call, ctx)
             : NamedOperand{};
}

NamedOperand JoinedOperand(const Expr& joined, SimContext& ctx) {
  return {.element = {.kind = SimSelfKind(&joined, ctx),
                      .type = {.width = 0,
                               .is_signed = false,
                               .four_state = SimSelf4State(&joined, ctx),
                               .known = true},
                      .parts = {}},
          .unpacked = 0,
          .source = {}};
}

NamedOperand CastOperand(const Expr& cast, SimContext& ctx) {
  const ArrayTypedefType kType =
      ArrayTypedefTypeOf(CastTypeKey(&cast, ctx), ctx);
  if (kType.element != nullptr)
    return DeclaredArray(*kType.element, kType.dims, {}, ctx);
  return {.element = {.kind = SimSelfKind(&cast, ctx),
                      .type = CastSelfType(&cast, ctx),
                      .parts = {}},
          .unpacked = 0,
          .source = {}};
}

NamedOperand MemberOrMethodOperand(const Expr* access, SimContext& ctx) {
  const NamedOperand kMember = AccessedOperand(access, ctx);
  return kMember.unpacked > 0 || kMember.element.type.known
             ? kMember
             : BuiltInMethodOperand(*access, *access, ctx);
}

NamedOperand RootOperand(const Expr* root, SimContext& ctx) {
  switch (root->kind) {
    case ExprKind::kCall:
      return CalledOperand(*root, ctx);
    case ExprKind::kCast:
      return CastOperand(*root, ctx);
    case ExprKind::kConcatenation:
    case ExprKind::kReplicate:
      return JoinedOperand(*root, ctx);
    case ExprKind::kMemberAccess:
      return MemberOrMethodOperand(root, ctx);
    case ExprKind::kIdentifier:
      return StartsAtAClassMember(root, ctx)
                 ? BareClassMember(root->text, ctx)
                 : ObjectOperand(IdentifierLookupKey(root), ctx);
    default:
      return {};
  }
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

template <typename Container>
std::vector<FixedDimShape> BoundsHeldIn(const Container& held, size_t levels) {
  std::vector<FixedDimShape> bounds(levels);
  bounds.push_back({held.element_array_size, held.element_array_lo,
                    held.element_array_descending});
  bounds.insert(bounds.end(), held.element_inner_dims.begin(),
                held.element_inner_dims.end());
  return bounds;
}

std::vector<FixedDimShape> PropertyBounds(
    const ClassTypeInfo::PropertyInfo& prop, size_t assoc_dims) {
  if (prop.queue_shape != nullptr) return BoundsHeldIn(*prop.queue_shape, 1);
  if (prop.assoc_shape != nullptr)
    return BoundsHeldIn(*prop.assoc_shape, assoc_dims);
  if (prop.dim_sizes.empty())
    return {
        FixedDimShape{prop.array_size, prop.array_lo, prop.array_descending}};
  std::vector<FixedDimShape> bounds;
  bounds.reserve(prop.dim_sizes.size());
  for (size_t d = 0; d < prop.dim_sizes.size(); ++d) {
    bounds.push_back(
        {prop.dim_sizes[d], prop.dim_los[d], prop.dim_descending[d]});
  }
  return bounds;
}

std::vector<FixedDimShape> BoundsOf(const OperandSource& source) {
  if (source.prop != nullptr)
    return PropertyBounds(*source.prop, source.assoc_dims);
  if (source.array != nullptr) return ArrayInfoDims(*source.array);
  if (source.queue != nullptr) return BoundsHeldIn(*source.queue, 1);
  if (source.assoc != nullptr)
    return BoundsHeldIn(*source.assoc, source.assoc_dims);
  if (source.field == nullptr || source.field->elem_dims.empty()) return {};
  return ArrayInfoDims(MemberArrayShape(*source.field, 0));
}

const StructTypeInfo* LayoutOf(const OperandSource& source, const Expr* root,
                               SimContext& ctx) {
  if (source.layout != nullptr) return source.layout;
  if (source.type != nullptr) return DeclaredTypeLayout(*source.type, ctx);
  if (source.field != nullptr) return HeldLayout(*source.field);
  return StructLayoutOfName(ArrayRootKey(root, ctx.GetArena()), ctx);
}

std::optional<size_t> SignedPartOf(const DeclaredParts& parts,
                                   SimContext& ctx) {
  if (parts.type != nullptr)
    return SignedPartSeenFrom(*parts.type, parts.scope, ctx);
  if (parts.field != nullptr) return parts.field->signed_part;
  if (parts.var == nullptr || !parts.var->signed_elem_depth)
    return std::nullopt;
  return *parts.var->signed_elem_depth + 1;
}

std::vector<PackedRange> PackedDimsOf(const DeclaredParts& parts,
                                      SimContext& ctx) {
  if (parts.type != nullptr)
    return PackedDimsSeenFrom(*parts.type, parts.scope, ctx);
  if (parts.field != nullptr) return parts.field->packed_dims;
  if (parts.var == nullptr || !parts.var->has_packed_range) return {};
  std::vector<PackedRange> dims = {parts.var->packed_range};
  dims.insert(dims.end(), parts.var->inner_packed_dims.begin(),
              parts.var->inner_packed_dims.end());
  return dims;
}

OperandType PartOfElement(const OperandType& element,
                          std::optional<size_t> selects, SimContext& ctx) {
  if (element.kind == ValueKind::kString) {
    return {.kind = ValueKind::kIntegral,
            .type = {8, true, false, true},
            .parts = {}};
  }
  if (element.kind != ValueKind::kIntegral) return {};
  return {.kind = ValueKind::kIntegral,
          .type = {0, selects && SignedPartOf(element.parts, ctx) == selects,
                   element.type.four_state, true},
          .parts = {}};
}

ValueKind KindOfMethod(const Expr& access, SimContext& ctx) {
  if (access.is_scope_resolution) return ValueKind::kUnknown;
  const std::string_view kMethod = access.rhs->text;
  if (kMethod == "name") {
    return EnumTypeOfExpr(access.lhs, ctx, ctx.GetArena()) != nullptr
               ? ValueKind::kString
               : ValueKind::kUnknown;
  }
  return SimSelfKind(access.lhs, ctx) == ValueKind::kString
             ? KindOfStringMethod(kMethod)
             : ValueKind::kUnknown;
}

ValueKind KindOfMember(const Expr& operand, const Expr& access,
                       SimContext& ctx) {
  const ValueKind kDeclared = DeclaredOperandType(&operand, ctx).kind;
  return kDeclared != ValueKind::kUnknown ? kDeclared
                                          : KindOfMethod(access, ctx);
}

ValueKind KindOfCall(const Expr& call, SimContext& ctx) {
  if (const DataType* result = DeclaredCallResult(&call, ctx))
    return KindOfStored(DeclaredElementKind(*result, ctx));
  return SelectsNamedMember(call.lhs) ? KindOfMember(call, *call.lhs, ctx)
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

ValueKind KindOfLeaf(const Expr& leaf, SimContext& ctx) {
  switch (leaf.kind) {
    case ExprKind::kTimeLiteral:
      return ValueKind::kReal;
    case ExprKind::kIdentifier:
    case ExprKind::kSelect:
      return DeclaredOperandType(&leaf, ctx).kind;
    case ExprKind::kMemberAccess:
      return KindOfMember(leaf, leaf, ctx);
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

struct ArrayRoot {
  const Expr* name;
  size_t selects;
};

ArrayRoot RootOfArray(const Expr* operand) {
  ArrayRoot root{.name = operand, .selects = 0};
  for (; root.name->kind == ExprKind::kSelect; root.name = root.name->base)
    ++root.selects;
  if (root.selects > 0 && operand->index_end != nullptr) --root.selects;
  return root;
}

template <typename Dim>
void DropSelected(std::vector<Dim>& dims, size_t selects) {
  dims.erase(dims.begin(), dims.begin() + static_cast<std::ptrdiff_t>(
                                              std::min(selects, dims.size())));
}

}  // namespace

ArrayOperand ArrayOperandOf(const Expr* operand, SimContext& ctx) {
  if (operand->kind == ExprKind::kTernary) {
    const ArrayOperand kFirst = ArrayOperandOf(operand->true_expr, ctx);
    return kFirst.dims > 0 ? kFirst : ArrayOperandOf(operand->false_expr, ctx);
  }
  const auto [kName, kSelects] = RootOfArray(operand);
  const NamedOperand kRoot = RootOperand(kName, ctx);
  if (kRoot.unpacked <= kSelects) return {};
  std::vector<uint32_t> sizes = SizesOf(kRoot.source);
  DropSelected(sizes, kSelects);
  return {.dims = kRoot.unpacked - kSelects,
          .element = kRoot.element,
          .sizes = std::move(sizes),
          .layout = LayoutOf(kRoot.source, kName, ctx),
          .is_assoc = kSelects < kRoot.source.assoc_dims};
}

std::vector<FixedDimShape> FixedBoundsOf(const Expr* operand, SimContext& ctx) {
  const auto [kName, kSelects] = RootOfArray(operand);
  std::vector<FixedDimShape> bounds = BoundsOf(RootOperand(kName, ctx).source);
  DropSelected(bounds, kSelects);
  bounds.erase(std::ranges::find(bounds, 0U, &FixedDimShape::size),
               bounds.end());
  return bounds;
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
  const NamedOperand kNamed = RootOperand(root, ctx);
  const bool kRange = operand->index_end != nullptr;
  if (selects > kNamed.unpacked) {
    return PartOfElement(
        kNamed.element,
        kRange ? std::nullopt : std::optional(selects - kNamed.unpacked), ctx);
  }
  return selects == kNamed.unpacked && !kRange ? kNamed.element : OperandType{};
}

const StructTypeInfo* StructLayoutOfValue(const Expr* value, SimContext& ctx) {
  if (value->kind == ExprKind::kTernary) {
    const StructTypeInfo* first = StructLayoutOfValue(value->true_expr, ctx);
    const StructTypeInfo* second = StructLayoutOfValue(value->false_expr, ctx);
    return first != nullptr && second != nullptr &&
                   SameStructType(*first, *second)
               ? first
               : nullptr;
  }
  if (value->kind == ExprKind::kCast)
    return ctx.FindStructType(CastTypeKey(value, ctx));
  const auto [kName, kSelects] = RootOfArray(value);
  const NamedOperand kRoot = RootOperand(kName, ctx);
  if (value->index_end != nullptr || kRoot.unpacked != kSelects) return nullptr;
  return LayoutOf(kRoot.source, kName, ctx);
}

std::optional<PackedLevel> CallResultLevel(const Expr* call, uint32_t width,
                                           SimContext& ctx) {
  const NamedOperand kResult = CalledOperand(*call, ctx);
  if (kResult.unpacked > 0) return std::nullopt;
  std::vector<PackedRange> dims = PackedDimsOf(kResult.element.parts, ctx);
  const auto kPart = static_cast<uint32_t>(width / PackedDimsSpan(dims));
  if (kPart > 1) dims.push_back(PackedRange::Implicit(kPart));
  return PackedDimsLevel(dims, 0);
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
