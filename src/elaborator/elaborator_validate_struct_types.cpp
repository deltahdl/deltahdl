#include <algorithm>
#include <cstddef>
#include <format>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/net_data_type.h"
#include "elaborator/net_or_variable_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/scope_value_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_param_scope_prefix.h"
#include "elaborator/type_ref_walks.h"
#include "elaborator/type_site_lookup.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static const RtlirParamDecl* ValueParamNamed(const RtlirModule* mod,
                                             std::string_view name) {
  for (const auto& p : mod->params) {
    if (p.name == name && !p.is_type_param) return &p;
  }
  return nullptr;
}

static std::optional<ValueShape> NamedValueShape(std::string_view name,
                                                 const RtlirModule* mod) {
  for (const auto& v : mod->variables) {
    if (v.name == name) return ValueShape{v.width, v.is_signed};
  }
  for (const auto& n : mod->nets) {
    if (n.name == name) return ValueShape{n.width, n.is_signed};
  }
  if (const RtlirParamDecl* pd = ValueParamNamed(mod, name)) {
    ParamStorageShape shape = ParamStorageShapeOf(*pd);
    return ValueShape{shape.width, shape.is_signed};
  }
  return std::nullopt;
}

static ValueShapeOf ShapesIn(const RtlirModule* mod) {
  return [mod](std::string_view name) { return NamedValueShape(name, mod); };
}

void AdoptExpressionType(DataType& dt, const std::optional<DataType>& type,
                         Arena& arena) {
  if (!type) {
    AdoptLogicVector(dt, {}, arena);
    return;
  }
  if (type->enum_members.empty()) {
    AdoptReferencedType(dt, *type);
    return;
  }
  AdoptWholeType(dt, *type);
  dt.type_ref_expr = nullptr;
}

static std::optional<DataType> ModuleValueType(std::string_view name,
                                               const TypeRefScope& scope) {
  const auto& ports = scope.decl->ports;
  auto port = std::ranges::find(ports, name, &PortDecl::name);
  if (port != ports.end()) return port->data_type;
  const ModuleItem* item = ItemNamed(scope.decl->items, name);
  if (item == nullptr || !PrecedesInText(item->loc, scope.reference)) {
    return std::nullopt;
  }
  return DeclaredValueType(*item, ShapesIn(scope.mod), scope.arena);
}

static const RtlirEnumMember* EnumConstantNamed(const RtlirModule* mod,
                                                std::string_view name,
                                                std::string_view& key) {
  for (const auto& [kEnumKey, kMembers] : mod->enum_types) {
    auto it =
        std::ranges::find_if(kMembers, [name](const RtlirEnumMember& member) {
          return member.IsVisibleAs(name);
        });
    if (it == kMembers.end()) continue;
    key = kEnumKey;
    return &*it;
  }
  return nullptr;
}

static void AdoptEnumerationType(DataType& dt, const RtlirEnumMember& constant,
                                 std::string_view key,
                                 const TypeRefScope& scope) {
  if (scope.typedefs.count(key) != 0) {
    AdoptReferencedType(dt, TypeNameToDataType(key));
    return;
  }
  AdoptWholeType(dt, *constant.enumeration);
}

static bool AdoptConstantType(DataType& dt, const NearestDeclaration& named,
                              Arena& arena) {
  if (named.loop_index != nullptr) {
    AdoptReferencedType(dt, TypeNameToDataType("integer"));
    return true;
  }
  const RtlirParamDecl* param = named.param;
  if (param == nullptr || param->is_type_param) return false;
  if (param->decl_type != nullptr && !param->decl_type_implicit) {
    AdoptReferencedType(dt, *param->decl_type);
    return true;
  }
  ParamStorageShape shape = ParamStorageShapeOf(*param);
  AdoptLogicVector(dt, {shape.width, shape.is_signed}, arena);
  return true;
}

static bool AdoptEnumConstantType(DataType& dt, std::string_view name,
                                  const NearestDeclaration& named,
                                  const TypeRefScope& scope) {
  if (named.net != nullptr) return false;
  if (const RtlirVariable* variable = named.variable) {
    if (!variable->is_enum_constant) return false;
    std::string_view key = variable->constant_of_enum;
    AdoptEnumerationType(dt, scope.mod->enum_types.at(key).front(), key, scope);
    return true;
  }
  std::string_view key;
  const RtlirEnumMember* imported = EnumConstantNamed(scope.mod, name, key);
  if (imported == nullptr) return false;
  AdoptEnumerationType(dt, *imported, key, scope);
  return true;
}

static bool DeclaresAType(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kTypedef ||
         item.kind == ModuleItemKind::kClassDecl;
}

static const PackageDecl* PackageOfScopedName(const Expr& ref,
                                              const CompilationUnit* unit) {
  return PackageDeclaring(unit, ref.rhs->text, [&](std::string_view package) {
    return package == ref.lhs->text;
  });
}

static bool IsPlainScopedName(const Expr& ref) {
  return ref.kind == ExprKind::kMemberAccess && ref.is_scope_resolution &&
         !ref.lhs->has_param_spec;
}

bool NamesPackageType(const Expr& ref, const CompilationUnit* unit) {
  if (!IsPlainScopedName(ref)) return false;
  const PackageDecl* pkg = PackageOfScopedName(ref, unit);
  return pkg != nullptr && DeclaresAType(*ItemNamed(pkg->items, ref.rhs->text));
}

static const ClassDecl* ModuleClassNamed(const Expr* prefix,
                                         const ModuleDecl* decl) {
  if (decl == nullptr || prefix->kind != ExprKind::kIdentifier) return {};
  for (const ModuleItem* item : decl->items) {
    if (item->kind == ModuleItemKind::kClassDecl &&
        item->class_decl != nullptr && item->class_decl->name == prefix->text)
      return item->class_decl;
  }
  return nullptr;
}

static bool NamesClassProperty(const Expr& ref, const TypeRefScope& scope) {
  if (ref.rhs == nullptr) return false;
  const std::vector<const ClassDecl*> kChain =
      ClassChainOfScopePrefix(ref.lhs, scope.unit);
  const ClassDecl* cls =
      kChain.empty() ? ModuleClassNamed(ref.lhs, scope.decl) : kChain.back();
  return cls != nullptr &&
         std::ranges::any_of(cls->members, [&](const ClassMember* m) {
           return m->kind == ClassMemberKind::kProperty &&
                  m->name == ref.rhs->text;
         });
}

static DataType PackageTypeNamedBy(const Expr& ref, const PackageDecl& pkg,
                                   const ModuleItem& item,
                                   const TypeRefScope& scope) {
  const std::string kKey = NamedTypeKey(pkg.name, item.name);
  auto base = item.unpacked_dims.empty() ? scope.typedefs.end()
                                         : scope.typedefs.find(kKey);
  return base != scope.typedefs.end() ? base->second : TypeSpelledBy(&ref);
}

static bool ResolveScopedTypeRef(DataType& dt, const Expr* ref,
                                 const TypeRefScope& scope) {
  if (ref->kind != ExprKind::kMemberAccess || !ref->is_scope_resolution ||
      NamesClassProperty(*ref, scope)) {
    return false;
  }
  if (ref->lhs->kind != ExprKind::kIdentifier || ref->lhs->has_param_spec) {
    AdoptReferencedType(dt, TypeSpelledBy(ref));
    return true;
  }
  if (ref->rhs == nullptr || ref->rhs->kind != ExprKind::kIdentifier) {
    return false;
  }
  std::string_view prefix = ref->lhs->text;
  if (const DataType* resolved =
          FindClassScopedTypedefType(prefix, ref->rhs->text, scope.unit)) {
    AdoptReferencedType(dt, *resolved);
    return true;
  }
  if (const DataType* bound =
          TypeRefThroughBoundPrefix(prefix, ref->rhs->text, scope.typedefs)) {
    AdoptReferencedType(dt, *bound);
    return true;
  }
  const PackageDecl* pkg = PackageOfScopedName(*ref, scope.unit);
  if (pkg == nullptr) return false;
  const ModuleItem& item = *ItemNamed(pkg->items, ref->rhs->text);
  AdoptReferencedType(
      dt, DeclaresAType(item)
              ? PackageTypeNamedBy(*ref, *pkg, item, scope)
              : ValueTypeBehindScope(
                    item, ScopeOfPackage(*pkg, *scope.unit, scope.constants),
                    scope.arena));
  return true;
}

static void AdoptOuterType(DataType& dt, const std::optional<DataType>& outer) {
  if (outer) AdoptReferencedType(dt, *outer);
}

static void ResolveNamedTypeRef(DataType& dt, std::string_view name,
                                const TypeRefScope& scope) {
  DataType spelled = TypeNameToDataType(name);
  if (spelled.kind != DataTypeKind::kNamed || scope.typedefs.count(name) != 0) {
    AdoptReferencedType(dt, spelled);
    return;
  }
  if (std::optional<DataType> own = ModuleValueType(name, scope)) {
    AdoptReferencedType(dt, *own);
    return;
  }
  AdoptOuterType(dt, OuterValueType(name, scope));
}

static bool AdoptRecordedValueType(
    DataType& dt, std::string_view name, const NearestDeclaration& named,
    std::unordered_map<std::string_view, DataTypeKind>& var_types,
    Arena& arena) {
  if (const RtlirVariable* variable = named.variable) {
    dt.kind = var_types[name];
    dt.is_signed = variable->is_signed;
    if (dt.kind == DataTypeKind::kLogic || dt.kind == DataTypeKind::kBit ||
        dt.kind == DataTypeKind::kReg) {
      SetTypeRefPackedDims(dt, variable->width, arena);
    }
    dt.type_ref_expr = nullptr;
    return true;
  }
  if (const RtlirNet* net = named.net) {
    AdoptLogicVector(dt, {net->width, net->is_signed}, arena);
    return true;
  }
  auto it = var_types.find(name);
  if (it == var_types.end()) return false;
  dt.kind = it->second;
  dt.type_ref_expr = nullptr;
  return true;
}

static void AdoptNearestType(
    DataType& dt, const NearestDeclaration& named, const TypeRefScope& scope,
    std::unordered_map<std::string_view, DataTypeKind>& var_types) {
  const std::string_view kName = dt.type_ref_expr->text;
  if (NamesAType(named)) {
    AdoptReferencedType(dt, TypeNameToDataType(kName));
    return;
  }
  if (named.imported != nullptr) {
    AdoptOuterType(dt, PackageValueType(named.imported->package, kName, scope));
    return;
  }
  if (AdoptConstantType(dt, named, scope.arena)) return;
  if (AdoptEnumConstantType(dt, kName, named, scope)) return;
  if (std::optional<DataType> declared =
          NetOrVariableType(*scope.mod, StoredName(named, kName))) {
    AdoptReferencedType(dt, *declared);
    return;
  }
  if (AdoptRecordedValueType(dt, kName, named, var_types, scope.arena)) return;
  ResolveNamedTypeRef(dt, kName, scope);
}

void Elaborator::ResolveTypeRef(DataType& dt, SourceLoc loc,
                                const RtlirModule* mod) {
  ResolveMemberTypeRefs(
      dt,
      [&](DataType& type) {
        std::vector<Expr*> dims = TypeRefUnpackedDims(type.type_ref_expr, mod);
        ResolveTypeRef(type, loc, mod);
        return dims;
      },
      arena_);
  if (!dt.type_ref_expr) {
    if (dt.kind == DataTypeKind::kNamed)
      RefreshFoldedTypeRef(dt.type_name, mod);
    return;
  }
  auto* ref = dt.type_ref_expr;
  CheckTypeRefArgInner(ref, loc, mod);
  const ModuleDecl* decl = module_decl_path_.back();
  const TypeRefScope kScope{.mod = mod,
                            .typedefs = typedefs_,
                            .unit = unit_,
                            .reference = ref->range.start,
                            .arena = arena_,
                            .decl = decl,
                            .constants = cu_param_scope_};
  ReportTypeRefPrefixNotAClass(
      ref, loc, {mod->params, typedefs_, class_names_, unit_}, diag_);
  if (ResolveScopedTypeRef(dt, ref, kScope)) return;
  if (std::optional<UnpackedArrayType> array = TypeRefValueArray(ref, mod)) {
    AdoptReferencedType(dt, array->element);
    return;
  }
  if (std::optional<DataType> returned = CalledFunctionType(ref)) {
    AdoptReferencedType(dt, *returned);
    return;
  }
  if (AdoptExpressionTypeRef(dt, ref, mod)) return;
  AdoptNearestType(dt,
                   NearestDeclarationOf(ref->text, *mod, gen_prefix_scopes_),
                   kScope, var_types_);
}

std::vector<Expr*> ResolveScopeTypeRef(DataType& dt,
                                       std::span<ModuleItem* const> items,
                                       Arena& arena) {
  const Expr* ref = dt.type_ref_expr;
  if (ref == nullptr || ref->kind != ExprKind::kIdentifier) return {};
  DataType spelled = TypeNameToDataType(ref->text);
  const ModuleItem* item = ItemNamed(items, ref->text);
  if (spelled.kind != DataTypeKind::kNamed ||
      (item != nullptr && item->kind == ModuleItemKind::kTypedef)) {
    AdoptReferencedType(dt, spelled);
    return {};
  }
  if (item == nullptr || !PrecedesInText(item->loc, ref->range.start))
    return {};
  DataType value = ScopeValueType(*item, items, arena);
  const std::vector<Expr*> kTaken = ResolveScopeTypeRef(value, items, arena);
  if (value.type_ref_expr != nullptr) return {};
  AdoptReferencedType(dt, value);
  std::vector<Expr*> dims = item->unpacked_dims;
  dims.insert(dims.end(), kTaken.begin(), kTaken.end());
  return dims;
}

static const ClassDecl* FindClassAmong(std::string_view name,
                                       const std::vector<ModuleItem*>& items) {
  for (const auto* item : items) {
    if (item != nullptr && item->kind == ModuleItemKind::kClassDecl &&
        item->class_decl != nullptr && item->class_decl->name == name) {
      return item->class_decl;
    }
  }
  return nullptr;
}

static void TakeUniqueMatch(const ClassDecl* found, const ClassDecl*& only,
                            bool& ambiguous) {
  if (found == nullptr) return;
  if (only != nullptr) ambiguous = true;
  only = found;
}

const ClassDecl* FindClassDecl(std::string_view name,
                               const CompilationUnit* unit) {
  for (const auto* cls : unit->classes) {
    if (cls->name == name) return cls;
  }
  const ClassDecl* only = nullptr;
  bool ambiguous = false;
  for (const auto* group :
       {&unit->modules, &unit->interfaces, &unit->programs, &unit->checkers}) {
    for (const auto* decl : *group) {
      TakeUniqueMatch(FindClassAmong(name, decl->items), only, ambiguous);
    }
  }
  for (const auto* pkg : unit->packages) {
    TakeUniqueMatch(FindClassAmong(name, pkg->items), only, ambiguous);
  }
  return ambiguous ? nullptr : only;
}

static void TakeDeclaringSite(const ClassDecl* cls,
                              const std::vector<ModuleItem*>& items,
                              SiteKind kind, TypeSite& found) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kClassDecl && item->class_decl == cls) {
      found = TypeSite{&items, items.size(), kind};
    }
  }
}

static const CompilationUnit* UnitDeclaring(const ClassDecl* cls,
                                            const CompilationUnit* among) {
  auto declared = among->declaring_units.find(cls);
  return declared == among->declaring_units.end() ? among : declared->second;
}

const ClassDecl* FindBaseClass(const ClassDecl* cls,
                               const CompilationUnit* among) {
  if (cls->base_class.empty()) return nullptr;
  const CompilationUnit* unit = UnitDeclaring(cls, among);
  const ClassDecl* in_package =
      FindClassInPackage(cls->base_class_scope, cls->base_class, unit);
  if (in_package != nullptr) return in_package;
  TypeSite site;
  TakeDeclaringSite(cls, unit->cu_items, SiteKind::kUnit, site);
  for (const auto* group :
       {&unit->modules, &unit->interfaces, &unit->programs, &unit->checkers}) {
    for (const auto* decl : *group) {
      TakeDeclaringSite(cls, decl->items, SiteKind::kModule, site);
    }
  }
  for (const auto* pkg : unit->packages) {
    TakeDeclaringSite(cls, pkg->items, SiteKind::kPackage, site);
  }
  const ClassDecl* seen =
      site.items == nullptr ? nullptr : ClassIn(*unit, site, cls->base_class);
  return seen != nullptr ? seen : FindClassDecl(cls->base_class, unit);
}

static void AppendClassAndNested(const ClassDecl* cls,
                                 std::vector<const ClassDecl*>& out) {
  out.push_back(cls);
  for (const auto* m : cls->members) {
    if (m->kind == ClassMemberKind::kClassDecl && m->nested_class != nullptr)
      AppendClassAndNested(m->nested_class, out);
  }
}

static void AppendClassDecls(const std::vector<ModuleItem*>& items,
                             std::vector<const ClassDecl*>& out);

static void AppendGenerateClassDecls(const ModuleItem* item,
                                     std::vector<const ClassDecl*>& out) {
  for (; item != nullptr; item = item->gen_else) {
    AppendClassDecls(item->gen_body, out);
    for (const auto& case_item : item->gen_case_items) {
      AppendClassDecls(case_item.body, out);
    }
  }
}

static void AppendClassDecls(const std::vector<ModuleItem*>& items,
                             std::vector<const ClassDecl*>& out) {
  for (const auto* item : items) {
    if (item == nullptr) continue;
    if (item->kind == ModuleItemKind::kClassDecl &&
        item->class_decl != nullptr) {
      AppendClassAndNested(item->class_decl, out);
    }
    AppendGenerateClassDecls(item, out);
  }
}

std::vector<const ClassDecl*> AllClassDecls(const CompilationUnit* unit) {
  std::vector<const ClassDecl*> out;
  for (const auto* cls : unit->classes) AppendClassAndNested(cls, out);
  for (const auto* group :
       {&unit->modules, &unit->interfaces, &unit->programs, &unit->checkers}) {
    for (const auto* decl : *group) AppendClassDecls(decl->items, out);
  }
  for (const auto* pkg : unit->packages) AppendClassDecls(pkg->items, out);
  return out;
}

static std::string_view NestedMemberKey(const ClassDecl* outer,
                                        std::string_view member,
                                        std::string key, Arena& arena) {
  if (outer == nullptr) return {};
  for (const auto* m : outer->members) {
    if (m->kind == ClassMemberKind::kClassDecl && m->name == member)
      return *arena.Create<std::string>(std::move(key));
  }
  return {};
}

std::string_view NestedClassKey(const DataType& dtype,
                                const CompilationUnit* unit, Arena& arena) {
  if (dtype.kind != DataTypeKind::kNamed || dtype.scope_name.empty()) return {};
  std::string_view key = NestedMemberKey(
      FindClassDecl(dtype.scope_name, unit), dtype.type_name,
      std::string(dtype.scope_name) + "::" + std::string(dtype.type_name),
      arena);
  if (!key.empty() || OuterScopePrefixes(dtype).empty()) return key;
  return NestedMemberKey(ClassOfChainedScope(dtype, unit), dtype.type_name,
                         TypeChainKey(dtype), arena);
}

std::string_view PackageClassKey(const DataType& dtype,
                                 const TypedefMap& typedefs,
                                 const CompilationUnit* unit, Arena& arena) {
  if (dtype.kind != DataTypeKind::kNamed || dtype.scope_name.empty()) return {};
  DataType end = LastTypeInChain(dtype, typedefs);
  if (end.scope_name.empty()) end.scope_name = dtype.scope_name;
  for (const auto* pkg : unit->packages) {
    if (pkg->name != end.scope_name) continue;
    for (const auto* item : pkg->items) {
      if (item->kind != ModuleItemKind::kClassDecl || !item->class_decl ||
          item->class_decl->name != end.type_name)
        continue;
      return *arena.Create<std::string>(std::string(end.scope_name) +
                                        "::" + std::string(end.type_name));
    }
  }
  return {};
}

static const ModuleItem* FindClassTypedef(const ClassDecl* cls,
                                          std::string_view member_name) {
  for (const auto* m : cls->members) {
    if (m->kind == ClassMemberKind::kTypedef && m->name == member_name) {
      return m->typedef_item;
    }
  }
  return nullptr;
}

const ModuleItem* FindClassScopedTypedefItem(std::string_view cls_name,
                                             std::string_view type_name,
                                             const CompilationUnit* unit) {
  const auto* cls = FindClassDecl(cls_name, unit);
  if (cls == nullptr) return nullptr;
  return FindClassTypedef(cls, type_name);
}

const DataType* FindClassScopedTypedefType(std::string_view cls_name,
                                           std::string_view type_name,
                                           const CompilationUnit* unit) {
  const ModuleItem* td = FindClassScopedTypedefItem(cls_name, type_name, unit);
  if (td == nullptr) return nullptr;
  return &td->typedef_type;
}

std::vector<Expr*> ScopedTypedefUnpackedDims(const Expr* ref,
                                             const TypeShapeTables& tables,
                                             const CompilationUnit* unit) {
  if (ref == nullptr || !IsPlainScopedName(*ref) ||
      ref->lhs->kind != ExprKind::kIdentifier || ref->rhs == nullptr ||
      ref->rhs->kind != ExprKind::kIdentifier)
    return {};
  if (const ModuleItem* td =
          FindClassScopedTypedefItem(ref->lhs->text, ref->rhs->text, unit))
    return td->unpacked_dims;
  const std::string kKey = NamedTypeKey(ref->lhs->text, ref->rhs->text);
  auto dims = tables.typedef_dims.find(kKey);
  return dims != tables.typedef_dims.end() ? dims->second
                                           : std::vector<Expr*>{};
}

const DataType* ClassTypedefNamedBy(const Expr& ref,
                                    const CompilationUnit* unit) {
  if (!IsPlainScopedName(ref) || ref.rhs == nullptr ||
      ref.rhs->kind != ExprKind::kIdentifier) {
    return nullptr;
  }
  const std::vector<const ClassDecl*> kChain =
      ClassChainOfScopePrefix(ref.lhs, unit);
  if (kChain.empty()) return nullptr;
  const ModuleItem* td = FindClassTypedef(kChain.back(), ref.rhs->text);
  return td == nullptr ? nullptr : &td->typedef_type;
}

const ModuleItem* ResolveClassScopedDeclType(DataType& dtype,
                                             const TypedefMap& typedefs,
                                             const CompilationUnit* unit) {
  if (dtype.kind != DataTypeKind::kNamed || dtype.scope_name.empty()) {
    return nullptr;
  }
  if (typedefs.count(TypeChainKey(dtype)) > 0) return nullptr;
  const ClassDecl* cls = ClassOfChainedScope(dtype, unit);
  if (cls == nullptr) return nullptr;
  const ModuleItem* td = FindClassTypedef(cls, dtype.type_name);
  if (td == nullptr) return nullptr;
  const DataType& resolved = td->typedef_type;
  dtype.kind = resolved.kind;
  dtype.is_signed = resolved.is_signed;
  dtype.type_name = resolved.type_name;
  dtype.packed_dim_left = resolved.packed_dim_left;
  dtype.packed_dim_right = resolved.packed_dim_right;
  dtype.extra_packed_dims = resolved.extra_packed_dims;
  return td;
}

static bool ClassDeclaresMember(const ClassDecl* cls, std::string_view name) {
  for (const auto* m : cls->members) {
    if (m->name == name) return true;
  }
  return false;
}

void ReportUnresolvedClassScopedType(const DataType& dtype, SourceLoc loc,
                                     const TypedefMap& typedefs,
                                     const CompilationUnit* unit,
                                     DiagEngine& diag) {
  if (dtype.kind != DataTypeKind::kNamed || dtype.scope_name.empty()) return;
  if (!dtype.type_params.empty()) return;
  if (typedefs.count(TypeChainKey(dtype)) > 0) return;
  const ClassDecl* cls = ClassOfChainedScope(dtype, unit);
  if (cls == nullptr) return;
  if (!cls->base_class.empty() || !cls->extends_interfaces.empty()) return;
  if (cls->members.empty()) return;
  if (ClassDeclaresMember(cls, dtype.type_name)) return;
  diag.Error(loc,
             std::format("class '{}' declares no type '{}'", dtype.scope_name,
                         dtype.type_name),
             Subclause("8.23"));
}

static std::unordered_map<std::string_view, const DataType*>
BuildSpecializationSubst(const ClassDecl* cls,
                         const std::vector<DataType>& args) {
  std::unordered_map<std::string_view, const DataType*> subst;
  for (size_t i = 0; i < args.size(); ++i) {
    if (!args[i].param_arg_name.empty()) {
      subst[args[i].param_arg_name] = &args[i];
    } else if (i < cls->params.size()) {
      subst[cls->params[i].first] = &args[i];
    }
  }
  size_t defaults = std::min(cls->params.size(), cls->param_types.size());
  for (size_t i = 0; i < defaults; ++i) {
    if (cls->param_types[i].kind == DataTypeKind::kImplicit) continue;
    subst.emplace(cls->params[i].first, &cls->param_types[i]);
  }
  return subst;
}

bool ResolveParameterizedType(DataType& dtype, const CompilationUnit* unit) {
  if (dtype.scope_name.empty() || dtype.type_params.empty()) return false;
  const auto* cls = FindClassDecl(dtype.scope_name, unit);
  if (!cls) return false;
  auto subst = BuildSpecializationSubst(cls, dtype.type_params);

  std::string_view param_name = dtype.type_name;
  if (!subst.count(param_name)) {
    const auto* td = FindClassTypedef(cls, dtype.type_name);
    if (!td) return false;
    param_name = td->typedef_type.type_name;
  }
  auto it = subst.find(param_name);
  if (it == subst.end()) return false;
  const DataType& resolved = *it->second;
  dtype.kind = resolved.kind;
  dtype.is_signed = resolved.is_signed;
  dtype.packed_dim_left = resolved.packed_dim_left;
  dtype.packed_dim_right = resolved.packed_dim_right;
  dtype.extra_packed_dims = resolved.extra_packed_dims;
  dtype.type_name = resolved.type_name;
  dtype.scope_name = {};
  dtype.type_params.clear();
  return true;
}

}  // namespace delta
