#include "elaborator/scoped_array_shape.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/aggregate_shape.h"
#include "elaborator/class_member_names.h"
#include "elaborator/elaborator_call_targets_internal.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/net_data_type.h"
#include "elaborator/queue_dim.h"
#include "elaborator/return_value_fit.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/type_site_lookup.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/value_kind.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

void AddDims(const std::vector<Expr*>& dims, const TypeSite& site,
             ScopedShape& shape) {
  for (const Expr* dim : dims) shape.dims.push_back({dim, site, shape.owner});
}

DataType Named(std::string_view scope_name, std::string_view name) {
  DataType type;
  type.kind = DataTypeKind::kNamed;
  type.scope_name = scope_name;
  type.type_name = name;
  return type;
}

TypeSite UnitSite(const DataScope& scope) {
  return {&scope.unit.cu_items, scope.unit.cu_items.size(), SiteKind::kUnit};
}

TypeSite InnermostSite(const DataScope& scope) {
  const TypeSite* innermost = scope.local_sites.Innermost();
  return innermost != nullptr ? *innermost : scope.Site();
}

bool StepTypeParameter(const DataScope& scope, ScopedShape& shape) {
  const std::string_view kName = shape.element.type->type_name;
  if (scope.tables == nullptr) return false;
  const auto kBound = scope.tables->typedefs.find(kName);
  if (kBound == scope.tables->typedefs.end()) return false;
  const auto kDims = scope.tables->typedef_dims.find(kName);
  if (kDims != scope.tables->typedef_dims.end())
    AddDims(kDims->second, scope.Site(), shape);
  shape.element.type = &kBound->second;
  return true;
}

bool IsLocalToClass(const ClassDecl& cls, std::string_view name,
                    const DataScope& scope) {
  std::unordered_set<std::string_view> local;
  scope.classes->AddLocalTypes(cls, local);
  return local.contains(name);
}

bool IsPlainName(const DataType& type) {
  return type.kind == DataTypeKind::kNamed && type.scope_name.empty();
}

bool IsNamedInClass(const ScopedShape& shape, const DataScope& scope) {
  return shape.owner != nullptr && IsPlainName(*shape.element.type) &&
         IsLocalToClass(*shape.owner, shape.element.type->type_name, scope);
}

const ClassMember* ClassTypedefBefore(const ClassDecl& cls,
                                      std::string_view name,
                                      const ClassMember* from,
                                      const DataScope& scope) {
  bool reached = from == nullptr;
  for (const ClassDecl* walked = &cls; walked != nullptr;
       walked = BaseClassIn(scope.unit, scope.Site(), *walked)) {
    const std::vector<ClassMember*>& members = walked->members;
    const auto kFrom = std::ranges::find(members, from);
    reached = reached || kFrom != members.end();
    if (!reached) continue;
    const auto kDef =
        std::find_if(members.begin(), kFrom, [&](const ClassMember* member) {
          return member->kind == ClassMemberKind::kTypedef &&
                 member->name == name;
        });
    if (kDef != kFrom) return *kDef;
  }
  return nullptr;
}

void StepClassTypedefs(const DataScope& scope, ScopedShape& shape) {
  const ClassMember* from = nullptr;
  while (IsNamedInClass(shape, scope)) {
    const std::string_view kName = shape.element.type->type_name;
    const ClassMember* def =
        ClassTypedefBefore(*shape.owner, kName, from, scope);
    if (def == nullptr) {
      shape.open = ChainMember(*shape.owner, ClassMemberKind::kTypedef, kName,
                               scope) == nullptr;
      return;
    }
    AddDims(def->typedef_item->unpacked_dims, scope.Site(), shape);
    shape.element.type = &def->typedef_item->typedef_type;
    from = def;
  }
}

bool StepTypedef(const DataScope& scope, ScopedShape& shape) {
  const FoundItem kDef =
      TypedefOf(scope.unit, shape.element.site, *shape.element.type);
  if (kDef.item == nullptr) return false;
  AddDims(kDef.item->unpacked_dims, kDef.site, shape);
  shape.element = {&kDef.item->typedef_type, kDef.site, 0};
  return true;
}

ScopedShape Followed(ScopedShape shape, const DataScope& scope) {
  shape.dims_written = !shape.dims.empty();
  StepClassTypedefs(scope, shape);
  const bool kParameter =
      !shape.open && IsPlainName(*shape.element.type) &&
      scope.module_types.contains(shape.element.type->type_name);
  if (kParameter) shape.open = !StepTypeParameter(scope, shape);
  while (!shape.open && StepTypedef(scope, shape)) {
  }
  return shape;
}

std::optional<ScopedShape> ShapeOfVar(const DeclaredVar& var,
                                      std::string_view name,
                                      const DataScope& scope) {
  ScopedShape shape;
  shape.owner = scope.Property(name) == &var ? scope.cls : nullptr;
  if (var.unpacked != nullptr) AddDims(*var.unpacked, scope.SiteOf(var), shape);
  shape.element = {var.type, scope.SiteOf(var), 0};
  shape.random = shape.owner != nullptr;
  shape.named = std::format("'{}'", name);
  return Followed(std::move(shape), scope);
}

std::optional<ScopedShape> ShapeOfItem(const FoundItem& found,
                                       std::string named,
                                       const DataScope& scope) {
  if (found.item == nullptr) return std::nullopt;
  ScopedShape shape;
  AddDims(found.item->unpacked_dims, found.site, shape);
  shape.element = {&found.item->data_type, found.site, 0};
  shape.named = std::move(named);
  return Followed(std::move(shape), scope);
}

std::optional<ScopedShape> ShapeOfProperty(const ClassDecl& cls,
                                           std::string_view name,
                                           std::string named,
                                           const DataScope& scope) {
  const ClassMember* property =
      ChainMember(cls, ClassMemberKind::kProperty, name, scope);
  if (property == nullptr) return std::nullopt;
  ScopedShape shape;
  shape.owner = &cls;
  AddDims(property->unpacked_dims, scope.Site(), shape);
  shape.element = {&property->data_type, scope.Site(), 0};
  shape.random = property->is_rand || property->is_randc;
  shape.named = std::move(named);
  return Followed(std::move(shape), scope);
}

struct CalledFunction {
  const ModuleItem* item = nullptr;
  TypeSite site = {};
  const ClassDecl* owner = nullptr;
};

CalledFunction MethodOf(const ClassDecl* cls, std::string_view name,
                        const DataScope& scope) {
  const ClassMember* method =
      cls == nullptr ? nullptr
                     : ChainMember(*cls, ClassMemberKind::kMethod, name, scope);
  return method == nullptr ? CalledFunction{}
                           : CalledFunction{method->method, scope.Site(), cls};
}

CalledFunction FunctionAt(const TypeSite& site, const DataType& named,
                          const DataScope& scope) {
  const FoundItem kFound =
      NamedItemOf(scope.unit, site, named, ModuleItemKind::kFunctionDecl);
  return {kFound.item, kFound.site, nullptr};
}

CalledFunction FunctionOfInstance(std::string_view instance,
                                  std::string_view name,
                                  const DataScope& scope) {
  for (const ModuleItem* item : scope.items) {
    if (item->kind != ModuleItemKind::kModuleInst ||
        item->inst_name != instance) {
      continue;
    }
    for (const auto* decls : {&scope.unit.modules, &scope.unit.interfaces}) {
      const auto kDecl =
          std::ranges::find(*decls, item->inst_module,
                            [](const ModuleDecl* decl) { return decl->name; });
      if (kDecl == decls->end()) continue;
      const std::vector<ModuleItem*>& items = (*kDecl)->items;
      return FunctionAt({&items, items.size(), SiteKind::kModule},
                        Named({}, name), scope);
    }
  }
  return {};
}

const ClassDecl* HolderClass(const Expr& holder, const DataScope& scope) {
  const bool kBase = holder.kind == ExprKind::kIdentifier &&
                     holder.text == "super" && scope.cls != nullptr;
  return kBase ? BaseClassIn(scope.unit, scope.Site(), *scope.cls)
               : HandleClass(holder, scope);
}

CalledFunction CalledIn(const Expr& callee, const DataScope& scope) {
  if (callee.kind == ExprKind::kIdentifier) {
    if (callee.scope_prefix == "$unit") {
      return FunctionAt(UnitSite(scope), Named({}, callee.text), scope);
    }
    const CalledFunction kMethod = MethodOf(scope.cls, callee.text, scope);
    return kMethod.item != nullptr ? kMethod
                                   : FunctionAt(InnermostSite(scope),
                                                Named({}, callee.text), scope);
  }
  if (callee.kind != ExprKind::kMemberAccess) return {};
  const std::string_view kName = callee.rhs->text;
  if (callee.is_scope_resolution) {
    const CalledFunction kInPackage =
        FunctionAt(scope.Site(), Named(callee.lhs->text, kName), scope);
    return kInPackage.item != nullptr
               ? kInPackage
               : MethodOf(ClassIn(scope.unit, scope.Site(), callee.lhs->text),
                          kName, scope);
  }
  const CalledFunction kMethod =
      MethodOf(HolderClass(*callee.lhs, scope), kName, scope);
  return kMethod.item != nullptr || callee.lhs->kind != ExprKind::kIdentifier
             ? kMethod
             : FunctionOfInstance(callee.lhs->text, kName, scope);
}

std::optional<ScopedShape> Selected(std::optional<ScopedShape> shape,
                                    const Expr& select) {
  if (!shape || shape->dims.empty()) return std::nullopt;
  shape->sliced = select.index_end != nullptr;
  if (!shape->sliced) shape->dims.erase(shape->dims.begin());
  return shape;
}

std::optional<ScopedShape> ShapeOfStructMember(const ScopedShape& holder,
                                               std::string_view name,
                                               std::string named,
                                               const DataScope& scope) {
  const DataType& type = *holder.element.type;
  if (!holder.dims.empty() || (type.kind != DataTypeKind::kStruct &&
                               type.kind != DataTypeKind::kUnion)) {
    return std::nullopt;
  }
  const auto kMember =
      std::ranges::find(type.struct_members, name, &StructMember::name);
  if (kMember == type.struct_members.end()) return std::nullopt;
  ScopedShape shape;
  const std::vector<Expr*> kOwnDims(
      kMember->unpacked_dims.begin(),
      kMember->unpacked_dims.end() -
          static_cast<std::ptrdiff_t>(kMember->adopted_unpacked_dims));
  AddDims(kOwnDims, holder.element.site, shape);
  shape.kept = std::make_shared<const DataType>(MemberWrittenType(*kMember));
  shape.element = {shape.kept.get(), holder.element.site, 0};
  shape.named = std::move(named);
  return Followed(std::move(shape), scope);
}

struct AskedFunction {
  const ModuleItem* item = nullptr;
  const AskedFunction* before = nullptr;
};

bool WasAsked(const ModuleItem* item, const AskedFunction* asked) {
  for (; asked != nullptr; asked = asked->before) {
    if (asked->item == item) return true;
  }
  return false;
}

std::optional<ScopedShape> ShapeOfResult(const CalledFunction& called,
                                         std::string_view name,
                                         const DataScope& scope,
                                         const AskedFunction* asked = nullptr);

std::optional<ScopedShape> ShapeOfReference(
    const Expr& ref, const TypeSite& site, const DataScope& scope,
    const AskedFunction* asked = nullptr) {
  if (ref.kind == ExprKind::kSelect) {
    return Selected(ShapeOfReference(*ref.base, site, scope, asked), ref);
  }
  if (ref.kind == ExprKind::kMemberAccess && !ref.is_scope_resolution) {
    const std::optional<ScopedShape> kHolder =
        ShapeOfReference(*ref.lhs, site, scope, asked);
    return kHolder ? ShapeOfStructMember(*kHolder, ref.rhs->text, {}, scope)
                   : std::nullopt;
  }
  const bool kCall = ref.kind == ExprKind::kCall;
  const Expr& named = kCall ? *ref.lhs : ref;
  const bool kScoped = named.kind == ExprKind::kMemberAccess;
  if (!kScoped && named.kind != ExprKind::kIdentifier) return std::nullopt;
  const TypeSite kAt = named.scope_prefix == "$unit" ? UnitSite(scope) : site;
  const DataType kName =
      kScoped ? Named(named.lhs->text, named.rhs->text) : Named({}, named.text);
  if (kCall) {
    return ShapeOfResult(FunctionAt(kAt, kName, scope), {}, scope, asked);
  }
  const FoundItem kVar =
      NamedItemOf(scope.unit, kAt, kName, ModuleItemKind::kVarDecl);
  if (kVar.item != nullptr) return ShapeOfItem(kVar, {}, scope);
  ScopedShape shape;
  shape.kept = std::make_shared<const DataType>(kName);
  shape.element = {shape.kept.get(), kAt, 0};
  return Followed(std::move(shape), scope);
}

std::optional<ScopedShape> ShapeOfResult(const CalledFunction& called,
                                         std::string_view name,
                                         const DataScope& scope,
                                         const AskedFunction* asked) {
  if (called.item == nullptr || WasAsked(called.item, asked)) {
    return std::nullopt;
  }
  std::string named = std::format("that '{}()' returns", name);
  if (const Expr* ref = called.item->return_type.written_type_ref) {
    const AskedFunction kNow{.item = called.item, .before = asked};
    std::optional<ScopedShape> shape =
        ShapeOfReference(*ref, called.site, scope, &kNow);
    if (shape) shape->named = std::move(named);
    return shape;
  }
  ScopedShape shape;
  if (called.item->return_array_elem_type.kind == DataTypeKind::kImplicit) {
    AddDims(called.item->return_array_dims, called.site, shape);
  }
  shape.element = {&called.item->return_type, called.site, 0};
  shape.owner = called.owner;
  shape.named = std::move(named);
  return Followed(std::move(shape), scope);
}

std::optional<ScopedShape> ShapeOfScopedName(const Expr& e,
                                             const DataScope& scope) {
  const std::string_view kScope = e.lhs->text;
  const std::string_view kName = e.rhs->text;
  std::string named = std::format("'{}::{}'", kScope, kName);
  const FoundItem kVar = NamedItemOf(
      scope.unit, scope.Site(), Named(kScope, kName), ModuleItemKind::kVarDecl);
  if (kVar.item != nullptr) return ShapeOfItem(kVar, std::move(named), scope);
  const ClassDecl* cls = ClassIn(scope.unit, scope.Site(), kScope);
  return cls == nullptr ? std::nullopt
                        : ShapeOfProperty(*cls, kName, std::move(named), scope);
}

std::optional<ScopedShape> ShapeOfMember(const Expr& e, const DataScope& scope,
                                         const ScopedIterator& iterator) {
  if (e.is_scope_resolution) return ShapeOfScopedName(e, scope);
  const std::string_view kName = e.rhs->text;
  const bool kPlainHolder = e.lhs->kind == ExprKind::kIdentifier;
  std::string named = kPlainHolder ? std::format("'{}.{}'", e.lhs->text, kName)
                                   : std::format("'{}'", kName);
  if (kPlainHolder && e.lhs->text == "this") {
    const DeclaredVar* own = scope.Property(kName);
    return own == nullptr ? std::nullopt : ShapeOfVar(*own, kName, scope);
  }
  if (const ClassDecl* cls = HolderClass(*e.lhs, scope)) {
    if (auto property = ShapeOfProperty(*cls, kName, std::move(named), scope)) {
      return property;
    }
    return ShapeOfResult(MethodOf(cls, kName, scope), kName, scope);
  }
  const std::optional<ScopedShape> kHolder =
      ShapeInScope(*e.lhs, scope, iterator);
  return kHolder ? ShapeOfStructMember(*kHolder, kName, std::move(named), scope)
                 : std::nullopt;
}

std::optional<ScopedShape> ShapeOfName(const Expr& e, const DataScope& scope,
                                       const ScopedIterator& iterator) {
  for (const ScopedIterator* at = &iterator; at != nullptr; at = at->outer) {
    if (at->visited == nullptr || e.text != at->name) continue;
    ScopedShape element = *at->visited;
    element.dims.erase(element.dims.begin());
    return element;
  }
  const DeclaredVar* var = scope.DeclaredBy(e);
  if (var != nullptr) return ShapeOfVar(*var, e.text, scope);
  return ShapeOfItem(NamedItemOf(scope.unit, InnermostSite(scope),
                                 Named({}, e.text), ModuleItemKind::kVarDecl),
                     std::format("'{}'", e.text), scope);
}

std::optional<DataType> IndexTypeOf(const Expr* dim) {
  std::optional<DataType> index = IndexDimType(dim);
  if (index && IsPlainName(*index) && index->type_name == "event") {
    index->kind = DataTypeKind::kEvent;
  }
  return index;
}

static const ClassDecl* ClassNamedBy(const CompilationUnit& unit,
                                     const TypeSite& site,
                                     const DataType& name) {
  return name.scope_name.empty()
             ? ClassIn(unit, site, name.type_name)
             : ScopedClass(unit, site, name.scope_name, name.type_name);
}

static const ClassDecl* ClassOfPrefix(const CompilationUnit& unit,
                                      const TypeSite& site,
                                      const DataType& type) {
  DataType prefix;
  prefix.kind = DataTypeKind::kNamed;
  prefix.type_name = type.scope_name;
  TypeSite at = site;
  if (!type.outer_scope_names.empty())
    prefix.scope_name = type.outer_scope_names.back();
  if (prefix.scope_name == "$unit") {
    at = {.items = &unit.cu_items,
          .end = unit.cu_items.size(),
          .kind = SiteKind::kUnit,
          .outer = nullptr,
          .actuals = nullptr};
    prefix.scope_name = {};
  }
  std::unordered_set<const ModuleItem*> followed;
  for (const ClassDecl* cls = ClassNamedBy(unit, at, prefix); cls == nullptr;
       cls = ClassNamedBy(unit, at, prefix)) {
    const FoundItem kTypedef = TypedefOf(unit, at, prefix);
    if (kTypedef.item == nullptr ||
        kTypedef.item->typedef_type.kind != DataTypeKind::kNamed ||
        !followed.insert(kTypedef.item).second)
      return nullptr;
    prefix = kTypedef.item->typedef_type;
    at = kTypedef.site;
  }
  return ClassNamedBy(unit, at, prefix);
}

bool NamesAType(const DataType& type, const TypeSite& site,
                const DataScope& scope) {
  if (type.kind != DataTypeKind::kNamed) return true;
  if (TypedefOf(scope.unit, site, type).item != nullptr) return true;
  if (!type.scope_name.empty()) {
    if (ScopedClass(scope.unit, site, type.scope_name, type.type_name) !=
        nullptr) {
      return true;
    }
    const ClassDecl* owner = ClassOfPrefix(scope.unit, site, type);
    if (NestedClassInHierarchy(owner, type.type_name, &scope.unit) != nullptr)
      return true;
    return owner != nullptr &&
           std::ranges::any_of(owner->members, [&](const ClassMember* m) {
             return m->kind == ClassMemberKind::kTypedef &&
                    m->name == type.type_name;
           });
  }
  return scope.local_types.contains(type.type_name) ||
         ClassIn(scope.unit, site, type.type_name) != nullptr;
}

const ClassDecl* ClassOfElement(const ScopedShape& shape,
                                const DataScope& scope) {
  const DataType& type = *shape.element.type;
  return type.scope_name.empty()
             ? ClassIn(scope.unit, shape.element.site, type.type_name)
             : ScopedClass(scope.unit, shape.element.site, type.scope_name,
                           type.type_name);
}

ValueKind KindOfCastInScope(const Expr& cast, const DataScope& scope) {
  const DataType kType = Named({}, CastTypeName(cast));
  ScopedShape shape;
  shape.element = {&kType, InnermostSite(scope), 0};
  shape.owner = scope.cls;
  shape = Followed(std::move(shape), scope);
  const ValueKind kKind =
      shape.dims.empty() ? ElementKindInScope(shape, scope) : ValueKind::kOther;
  return kKind == ValueKind::kUnknown ? ValueKind::kIntegral : kKind;
}

ValueKind KindOfUnshaped(const Expr& e, const DataScope& scope,
                         const ScopedIterator& iterator) {
  if (e.kind == ExprKind::kCall && e.lhs->kind == ExprKind::kMemberAccess) {
    return KindOfStringMethod(e.lhs->rhs->text);
  }
  if (e.kind != ExprKind::kSelect) return ValueKind::kUnknown;
  const ValueKind kWhole = ValueKindInScope(*e.base, scope, iterator);
  return kWhole == ValueKind::kIntegral || kWhole == ValueKind::kString
             ? ValueKind::kIntegral
             : ValueKind::kUnknown;
}

std::optional<ScopedShape> ShapeOfCall(const Expr& call,
                                       const DataScope& scope) {
  const Expr& callee = *call.lhs;
  const std::string_view kName =
      callee.kind == ExprKind::kMemberAccess ? callee.rhs->text : callee.text;
  return ShapeOfResult(CalledIn(callee, scope), kName, scope);
}

}  // namespace

std::optional<ScopedShape> ShapeInScope(const Expr& e, const DataScope& scope,
                                        const ScopedIterator& iterator) {
  switch (e.kind) {
    case ExprKind::kIdentifier:
      return ShapeOfName(e, scope, iterator);
    case ExprKind::kSelect:
      return Selected(ShapeInScope(*e.base, scope, iterator), e);
    case ExprKind::kMemberAccess:
      return ShapeOfMember(e, scope, iterator);
    case ExprKind::kCall:
      return ShapeOfCall(e, scope);
    default:
      return std::nullopt;
  }
}

UnpackedKind DimKindInScope(const SitedDim& dim, const DataScope& scope) {
  if (dim.dim == nullptr) return UnpackedKind::kDynamic;
  if (IsQueueDim(dim.dim)) return UnpackedKind::kQueue;
  const bool kWildcard =
      dim.dim->kind == ExprKind::kIdentifier && dim.dim->text == "*";
  if (kWildcard || dim.dim->kind == ExprKind::kTypeRef) {
    return UnpackedKind::kAssociative;
  }
  const std::optional<DataType> kIndex = IndexTypeOf(dim.dim);
  const bool kOfClass = kIndex && dim.owner != nullptr &&
                        IsPlainName(*kIndex) &&
                        IsLocalToClass(*dim.owner, kIndex->type_name, scope);
  return kOfClass || (kIndex && NamesAType(*kIndex, dim.site, scope))
             ? UnpackedKind::kAssociative
             : UnpackedKind::kFixed;
}

namespace {

std::optional<ScopedShape> IndexShape(const ScopedShape& shape,
                                      const DataScope& scope) {
  const SitedDim& dim = shape.dims.front();
  if (dim.dim->kind == ExprKind::kTypeRef && dim.dim->type_value == nullptr) {
    return ShapeOfReference(*dim.dim->lhs, dim.site, scope);
  }
  std::optional<DataType> index = IndexTypeOf(dim.dim);
  if (!index) return std::nullopt;
  ScopedShape written;
  written.owner = dim.owner;
  written.kept = std::make_shared<const DataType>(*std::move(index));
  written.element = {written.kept.get(), dim.site, 0};
  return Followed(std::move(written), scope);
}

CheckedType CheckedTypeOf(const ScopedShape& value, const DataScope& scope) {
  CheckedType checked;
  if (value.element.type->kind == DataTypeKind::kNamed) {
    checked.cls = ClassOfElement(value, scope);
    checked.class_args = value.element.type->type_params;
  } else {
    checked.type = *value.element.type;
  }
  return checked;
}

}  // namespace

ValueKind IndexKindInScope(const ScopedShape& shape, const DataScope& scope) {
  const std::optional<ScopedShape> kIndex = IndexShape(shape, scope);
  return kIndex ? ElementKindInScope(*kIndex, scope) : ValueKind::kUnknown;
}

bool TakesIndexInScope(const ScopedShape& array, const ScopedShape& argument,
                       const DataScope& scope) {
  const std::optional<ScopedShape> kIndex = IndexShape(array, scope);
  if (!kIndex || kIndex->open || !kIndex->dims.empty()) return true;
  if (!argument.dims.empty()) return false;
  return argument.open ||
         ReturnValueFits(CheckedTypeOf(argument, scope),
                         CheckedTypeOf(*kIndex, scope), {&scope.unit, nullptr});
}

std::string_view NameGiven(const Expr& call, std::size_t at,
                           std::string_view by_default) {
  const bool kGiven = at < call.args.size() && call.args[at] != nullptr;
  return kGiven ? call.args[at]->text : by_default;
}

const ScopedIterator* IteratorIndexed(const Expr& access,
                                      const ScopedIterator& iterator) {
  if (access.kind != ExprKind::kMemberAccess ||
      access.lhs->kind != ExprKind::kIdentifier) {
    return nullptr;
  }
  for (const ScopedIterator* at = &iterator; at != nullptr; at = at->outer) {
    if (at->visited == nullptr || access.lhs->text != at->name) continue;
    return access.rhs->text == at->index_method ? at : nullptr;
  }
  return nullptr;
}

ValueKind ElementKindInScope(const ScopedShape& shape, const DataScope& scope) {
  if (shape.open) return ValueKind::kUnknown;
  const DataType& type = *shape.element.type;
  if (type.kind == DataTypeKind::kStruct || type.kind == DataTypeKind::kUnion) {
    return IsUnpackedAggregate(&type) ? ValueKind::kOther
                                      : ValueKind::kIntegral;
  }
  if (type.kind != DataTypeKind::kNamed) return KindOfTypeKind(type.kind);
  return ClassOfElement(shape, scope) == nullptr ? ValueKind::kUnknown
                                                 : ValueKind::kOther;
}

ValueKind ValueKindInScope(const Expr& e, const DataScope& scope,
                           const ScopedIterator& iterator) {
  return KindOfOperands(&e, [&](const Expr& leaf) {
    if (leaf.kind == ExprKind::kCast) return KindOfCastInScope(leaf, scope);
    const Expr& read = leaf.kind == ExprKind::kCall ? *leaf.lhs : leaf;
    if (const ScopedIterator* at = IteratorIndexed(read, iterator)) {
      return at->visited->dims.front().dim != nullptr &&
                     DimKindInScope(at->visited->dims.front(), scope) ==
                         UnpackedKind::kAssociative
                 ? IndexKindInScope(*at->visited, scope)
                 : ValueKind::kIntegral;
    }
    const std::optional<ScopedShape> kShape =
        ShapeInScope(leaf, scope, iterator);
    if (!kShape) return KindOfUnshaped(leaf, scope, iterator);
    return kShape->dims.empty() ? ElementKindInScope(*kShape, scope)
                                : ValueKind::kOther;
  });
}

}  // namespace delta
