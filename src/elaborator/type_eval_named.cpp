#include <algorithm>
#include <cstddef>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/std_package.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

std::vector<std::string_view> OuterScopePrefixes(const DataType& dt) {
  std::vector<std::string_view> prefixes = dt.outer_scope_names;
  if (!prefixes.empty() && prefixes.front() == "$unit")
    prefixes.erase(prefixes.begin());
  return prefixes;
}

std::string TypeChainKey(const DataType& type) {
  if (type.scope_name.empty()) return std::string(type.type_name);
  std::string key;
  for (std::string_view prefix : OuterScopePrefixes(type))
    key += std::string(prefix) + "::";
  return key + std::string(type.scope_name) +
         "::" + std::string(type.type_name);
}

const std::vector<DataType>& ArgumentsOfLastName(const DataType& type) {
  static const std::vector<DataType> kNone;
  const bool kOfTheScope =
      type.scope_param_assignment_written && !type.param_assignment_written;
  return kOfTheScope ? kNone : type.type_params;
}

std::optional<DataType> ThroughBoundPrefix(const DataType& dtype,
                                           const TypedefMap& typedefs) {
  if (dtype.scope_name.empty() || !dtype.outer_scope_names.empty())
    return std::nullopt;
  auto bound = typedefs.find(dtype.scope_name);
  if (bound == typedefs.end()) return std::nullopt;
  const DataType& cls = bound->second;
  if (cls.kind != DataTypeKind::kNamed || !cls.scope_name.empty() ||
      !cls.type_params.empty() || cls.type_name == dtype.scope_name)
    return std::nullopt;
  DataType through = dtype;
  through.scope_name = cls.type_name;
  return through;
}

std::string ThroughTypedefPrefixes(std::string key,
                                   const TypedefMap& typedefs) {
  for (std::size_t hop = 0; hop <= typedefs.size() && !typedefs.contains(key);
       ++hop) {
    const std::size_t kCut = key.rfind("::");
    if (kCut == std::string::npos) return key;
    auto bound = typedefs.find(std::string_view(key).substr(0, kCut));
    if (bound == typedefs.end() || bound->second.kind != DataTypeKind::kNamed ||
        !ArgumentsOfLastName(bound->second).empty())
      return key;
    std::string through = TypeChainKey(bound->second) + key.substr(kCut);
    if (through == key) return key;
    key = std::move(through);
  }
  return key;
}

static const DataType* UnlessIncomplete(const DataType& declared) {
  const bool kIsForward = declared.kind == DataTypeKind::kImplicit &&
                          declared.type_ref_expr == nullptr;
  return kIsForward ? nullptr : &declared;
}

const DataType* FindNamedType(const DataType& dtype,
                              const TypedefMap& typedefs) {
  if (dtype.kind != DataTypeKind::kNamed || dtype.names_class) return nullptr;
  if (!dtype.scope_name.empty()) {
    auto qit =
        typedefs.find(ThroughTypedefPrefixes(TypeChainKey(dtype), typedefs));
    if (qit != typedefs.end()) return UnlessIncomplete(qit->second);
    return StdClassEnumType(dtype);
  }
  auto it = typedefs.find(dtype.type_name);
  return (it != typedefs.end()) ? UnlessIncomplete(it->second) : nullptr;
}

static bool IsBareTypeName(const DataType& type) {
  return type.kind == DataTypeKind::kNamed && type.scope_name.empty();
}

DataType InPackageScope(const DataType& type, const PackageDecl& package) {
  DataType scoped = type;
  if (!IsBareTypeName(type)) return scoped;
  for (const ModuleItem* item : package.items) {
    const bool kDeclaresIt = item->kind == ModuleItemKind::kClassDecl
                                 ? item->class_decl->name == type.type_name
                                 : item->kind == ModuleItemKind::kTypedef &&
                                       item->name == type.type_name;
    if (kDeclaresIt) {
      scoped.scope_name = package.name;
    }
  }
  return scoped;
}

static bool PackageDeclaresTypedef(const CompilationUnit& unit,
                                   std::string_view package,
                                   std::string_view name) {
  return std::ranges::any_of(unit.packages, [&](const PackageDecl* pkg) {
    return pkg->name == package &&
           std::ranges::any_of(pkg->items, [name](const ModuleItem* item) {
             return item->kind == ModuleItemKind::kTypedef &&
                    item->name == name;
           });
  });
}

std::string_view ImportedTypeSource(const std::vector<ModuleItem*>& items,
                                    std::size_t end, std::string_view name,
                                    const CompilationUnit& unit) {
  std::string_view wildcard;
  for (std::size_t i = 0; i < end; ++i) {
    const ImportItem& imported = items[i]->import_item;
    if (items[i]->kind != ModuleItemKind::kImportDecl ||
        !PackageDeclaresTypedef(unit, imported.package_name, name))
      continue;
    if (!imported.is_wildcard) {
      if (imported.item_name == name) return imported.package_name;
    } else {
      wildcard = imported.package_name;
    }
  }
  return wildcard;
}

DataType InUnitScope(const DataType& type, const CompilationUnit& unit) {
  DataType scoped = type;
  if (!IsBareTypeName(type)) return scoped;
  const bool kDeclared =
      std::ranges::any_of(unit.cu_items, [&](const ModuleItem* item) {
        return item->kind == ModuleItemKind::kTypedef &&
               item->name == type.type_name &&
               item->typedef_type.kind != DataTypeKind::kImplicit;
      });
  scoped.scope_name =
      kDeclared ? std::string_view("$unit")
                : ImportedTypeSource(unit.cu_items, unit.cu_items.size(),
                                     type.type_name, unit);
  return scoped;
}

DataType InPackageScopeAt(const DataType& type, const PackageDecl& package,
                          std::size_t end, const CompilationUnit& unit) {
  DataType scoped = InPackageScope(type, package);
  if (IsBareTypeName(scoped))
    scoped.scope_name =
        ImportedTypeSource(package.items, end, type.type_name, unit);
  return scoped;
}

DataType EnumBaseType(const DataType& enumeration) {
  DataType base;
  if (enumeration.enum_base_kind == DataTypeKind::kNamed) {
    base.kind = DataTypeKind::kNamed;
    base.type_name = enumeration.enum_base_name;
  } else if (enumeration.enum_base_kind == DataTypeKind::kImplicit) {
    base.kind = DataTypeKind::kInt;
    base.is_signed = true;
  } else {
    base.kind = enumeration.enum_base_kind;
    base.is_signed = enumeration.is_signed;
    base.packed_dim_left = enumeration.packed_dim_left;
    base.packed_dim_right = enumeration.packed_dim_right;
    base.extra_packed_dims = enumeration.extra_packed_dims;
  }
  return base;
}

DataType InClassScope(const DataType& type, const ClassDecl& cls,
                      std::string_view scope) {
  DataType scoped = type;
  if (!IsBareTypeName(type)) return scoped;
  for (const ClassMember* m : cls.members) {
    if (m->kind == ClassMemberKind::kTypedef && m->name == type.type_name) {
      scoped.scope_name = scope;
    }
  }
  return scoped;
}

DataType InClassScope(const DataType& type, const ClassDecl& cls) {
  return InClassScope(type, cls, cls.name);
}

DataType WithElementType(const DataType& declared, const DataType& element) {
  if (declared.packed_dim_left == nullptr) return element;
  DataType merged = element;
  merged.packed_dim_left = declared.packed_dim_left;
  merged.packed_dim_right = declared.packed_dim_right;
  merged.extra_packed_dims = declared.extra_packed_dims;
  if (element.packed_dim_left != nullptr)
    merged.extra_packed_dims.emplace_back(element.packed_dim_left,
                                          element.packed_dim_right);
  merged.extra_packed_dims.insert(merged.extra_packed_dims.end(),
                                  element.extra_packed_dims.begin(),
                                  element.extra_packed_dims.end());
  merged.is_signed = declared.is_signed;
  return merged;
}

static void ScopeTypedefName(std::string_view type_name,
                             std::string_view& scope_name,
                             const TypedefScopes& scopes) {
  auto declarer = scopes.find(type_name);
  if (scope_name.empty() && declarer != scopes.end())
    scope_name = declarer->second;
}

static void ScopeTypedefMembers(DataType& type, const TypedefScopes& scopes,
                                Arena& arena) {
  for (StructMember& m : type.struct_members) {
    if (m.nested_type != nullptr) {
      auto* nested = arena.Create<DataType>(*m.nested_type);
      ScopeTypedefMembers(*nested, scopes, arena);
      m.nested_type = nested;
      continue;
    }
    ScopeTypedefName(m.type_name, m.scope_name, scopes);
  }
}

DataType InTypedefScopes(const DataType& type, const TypedefScopes& scopes,
                         Arena& arena) {
  DataType scoped = type;
  ScopeTypedefName(scoped.type_name, scoped.scope_name, scopes);
  ScopeTypedefMembers(scoped, scopes, arena);
  return scoped;
}

void EnterTypedefScope(TypedefScopes& scopes, const ModuleItem& td,
                       std::string_view scope) {
  if (td.typedef_type.kind != DataTypeKind::kImplicit) scopes[td.name] = scope;
}

DataType PackageTypedefType(const ModuleItem& item, const PackageDecl& pkg,
                            Arena& arena) {
  TypedefScopes declared;
  const auto kAt = std::find(pkg.items.begin(), pkg.items.end(), &item);
  for (auto earlier = pkg.items.begin(); earlier != kAt; ++earlier) {
    if ((*earlier)->kind == ModuleItemKind::kTypedef)
      EnterTypedefScope(declared, **earlier, pkg.name);
  }
  return InTypedefScopes(InPackageScope(item.typedef_type, pkg), declared,
                         arena);
}

std::vector<const DataType*> ChainOfTypes(const DataType& first,
                                          const NextType& next) {
  std::vector<const DataType*> chain = {&first};
  while (chain.back()->kind == DataTypeKind::kNamed) {
    const DataType* named = next(*chain.back());
    if (named == nullptr || std::ranges::find(chain, named) != chain.end())
      break;
    chain.push_back(named);
  }
  return chain;
}

std::vector<const DataType*> TypesInChain(const DataType& dtype,
                                          const TypedefMap& typedefs) {
  return ChainOfTypes(dtype, [&typedefs](const DataType& named) {
    return FindNamedType(named, typedefs);
  });
}

std::vector<const DataType*> TypesNamed(std::string_view name,
                                        const TypedefMap& typedefs) {
  const auto kFound = typedefs.find(name);
  if (kFound == typedefs.end()) return {};
  return TypesInChain(kFound->second, typedefs);
}

const DataType& LastTypeInChain(const DataType& dtype,
                                const TypedefMap& typedefs) {
  const DataType* type = &dtype;
  for (std::size_t steps = 0; steps <= typedefs.size(); ++steps) {
    const DataType* named = FindNamedType(*type, typedefs);
    if (named == nullptr) break;
    type = named;
  }
  return *type;
}

DataTypeKind ResolvedTypeKind(const DataType& dtype,
                              const TypedefMap& typedefs) {
  return LastTypeInChain(dtype, typedefs).kind;
}

const DataType* TypeAtChainEnd(const DataType& dtype,
                               const TypedefMap& typedefs) {
  if (ResolvedTypeKind(dtype, typedefs) == DataTypeKind::kNamed) return nullptr;
  const DataType* type = &dtype;
  while (type->kind == DataTypeKind::kNamed)
    type = FindNamedType(*type, typedefs);
  return type;
}

const DataType* MemberNamedType(const StructMember& m,
                                const TypedefMap& typedefs) {
  DataType named;
  named.kind = m.type_kind;
  named.type_name = m.type_name;
  named.scope_name = m.scope_name;
  named.outer_scope_names = m.outer_scope_names;
  named.names_class = m.sized_as_handle;
  return FindNamedType(named, typedefs);
}

static const DataType* StagedArrayOfStructures(const StructMember& m,
                                               const DataType& named,
                                               const TypedefMap& typedefs,
                                               Arena& arena) {
  const DataType* end = TypeAtChainEnd(named, typedefs);
  if (end == nullptr || !WritesAStructure(*end)) return nullptr;
  auto* array = arena.Create<DataType>(*end);
  StackPackedDims(MemberWrittenType(m), typedefs, *array);
  return array->packed_dim_left != nullptr ? array : nullptr;
}

static const DataType* NestedAggregateSource(const StructMember& m,
                                             const TypedefMap& typedefs,
                                             Arena& arena) {
  if (m.nested_type) return m.nested_type;
  const DataType* named = MemberNamedType(m, typedefs);
  if (named == nullptr) return nullptr;
  return WritesAStructure(*named) && m.packed_dim_left == nullptr
             ? named
             : StagedArrayOfStructures(m, *named, typedefs, arena);
}

static std::string_view ScopeOfKey(std::string_view key) {
  const std::size_t kSeparator = key.rfind("::");
  return kSeparator == std::string_view::npos ? std::string_view{}
                                              : key.substr(0, kSeparator);
}

static std::string_view ScopeDeclaring(std::string_view name,
                                       std::string_view scope,
                                       const TypedefMap& typedefs,
                                       const HandleTypeNames& names) {
  for (; !scope.empty() && scope != "$unit"; scope = ScopeOfKey(scope)) {
    const std::string kKey = std::format("{}::{}", scope, name);
    if (auto it = typedefs.find(kKey); it != typedefs.end())
      return ScopeOfKey(it->first);
    if (auto it = names.classes.find(kKey); it != names.classes.end())
      return ScopeOfKey(*it);
    if (auto it = names.covergroups.find(kKey); it != names.covergroups.end())
      return ScopeOfKey(*it);
  }
  return {};
}

static DataType LastTypeSeenFrom(DataType written, std::string_view scope,
                                 const TypedefMap& typedefs,
                                 const HandleTypeNames& names) {
  if (IsBareTypeName(written))
    written.scope_name =
        ScopeDeclaring(written.type_name, scope, typedefs, names);
  DataType end = LastTypeInChain(written, typedefs);
  if (IsBareTypeName(end))
    end.scope_name = ScopeDeclaring(
        end.type_name, ScopeOfKey(TypeChainKey(written)), typedefs, names);
  return end;
}

static bool IsOneOf(const DataType& end,
                    const std::unordered_set<std::string_view>& names) {
  return names.contains(end.type_name) || names.contains(TypeChainKey(end));
}

static bool IndexNamesClass(const StructMember& m, const TypedefMap& typedefs,
                            const HandleTypeNames& names,
                            std::string_view scope) {
  if (m.unpacked_dims.size() != 1 || m.unpacked_dims[0] == nullptr)
    return false;
  const DataType kSpelled = TypeSpelledBy(m.unpacked_dims[0]);
  if (kSpelled.kind != DataTypeKind::kNamed) return false;
  return IsOneOf(LastTypeSeenFrom(kSpelled, scope, typedefs, names),
                 names.classes);
}

static void RestoreWrittenName(StructMember& m) {
  if (!m.sized_as_handle) return;
  m.type_name = m.written_type_name;
  m.scope_name = m.written_scope_name;
  m.outer_scope_names = m.written_outer_scope_names;
  m.resolved_width = m.written_resolved_width;
  m.sized_as_handle = false;
}

static void SizeAsHandle(StructMember& m, std::string_view type_name,
                         std::string_view scope_name,
                         const std::vector<std::string_view>& outer_scopes) {
  m.sized_as_handle = true;
  m.written_type_name = m.type_name;
  m.written_scope_name = m.scope_name;
  m.written_outer_scope_names = m.outer_scope_names;
  m.written_resolved_width = m.resolved_width;
  m.type_name = type_name;
  m.scope_name = scope_name;
  m.outer_scope_names = outer_scopes;
  m.resolved_width = kClassMemberHandleWidth;
}

void SizeClassHandleMembers(DataType& dt, const TypedefMap& typedefs,
                            const HandleTypeNames& names,
                            std::string_view scope) {
  for (StructMember& m : dt.struct_members) {
    RestoreWrittenName(m);
    m.indexed_by_class = IndexNamesClass(m, typedefs, names, scope);
    DataType written;
    written.kind = m.type_kind;
    written.type_name = m.type_name;
    written.scope_name = m.scope_name;
    written.outer_scope_names = m.outer_scope_names;
    const DataType kEnd = LastTypeSeenFrom(written, scope, typedefs, names);
    if (!IsOneOf(kEnd, names.classes) && !IsOneOf(kEnd, names.covergroups))
      continue;
    SizeAsHandle(m, kEnd.type_name, kEnd.scope_name, kEnd.outer_scope_names);
  }
}

static bool SizedAlike(const DataType& a, const DataType& b) {
  for (std::size_t i = 0; i < a.struct_members.size(); ++i) {
    const StructMember& x = a.struct_members[i];
    const StructMember& y = b.struct_members[i];
    if (x.resolved_width != y.resolved_width ||
        x.nested_type != y.nested_type ||
        x.indexed_by_class != y.indexed_by_class)
      return false;
  }
  return true;
}

void SizeNestedClassHandleMembers(DataType& dt, const TypedefMap& typedefs,
                                  const HandleTypeNames& names, Arena& arena,
                                  std::string_view scope) {
  SizeClassHandleMembers(dt, typedefs, names, scope);
  for (StructMember& m : dt.struct_members) {
    if (m.nested_type == nullptr || m.nested_type->struct_members.empty())
      continue;
    DataType sized = *m.nested_type;
    SizeNestedClassHandleMembers(sized, typedefs, names, arena, scope);
    if (SizedAlike(sized, *m.nested_type)) continue;
    m.nested_type = arena.Create<DataType>(std::move(sized));
  }
}

void SizeTypedefClassHandleMembers(TypedefMap& typedefs,
                                   const HandleTypeNames& names, Arena& arena) {
  for (auto& [kKey, type] : typedefs) {
    SizeNestedClassHandleMembers(type, typedefs, names, arena,
                                 ScopeOfKey(kKey));
  }
}

void ResolveNestedAggregateTypes(DataType& dt, const TypedefMap& typedefs,
                                 Arena& arena, const ScopeMap* scope) {
  for (auto& m : dt.struct_members) {
    const DataType* src = NestedAggregateSource(m, typedefs, arena);
    if (src == nullptr) {
      if (const DataType* named = MemberNamedType(m, typedefs)) {
        m.resolved_width = scope != nullptr
                               ? NamedMemberWidthIn(m, *named, typedefs, *scope)
                               : EvalStructMemberWidth(m, typedefs);
      }
      continue;
    }
    auto* copy = arena.Create<DataType>(*src);
    if (scope != nullptr) FoldTypeDims(*copy, *scope, arena);
    ResolveNestedAggregateTypes(*copy, typedefs, arena, scope);
    m.nested_type = copy;
  }
}

void RecordTypedef(TypedefMap& typedefs, std::string_view name,
                   const DataType& type) {
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty() ||
      type.type_name != name) {
    typedefs[name] = type;
    return;
  }
  auto outer = typedefs.find(name);
  if (outer == typedefs.end() || type.packed_dim_left == nullptr) return;
  DataType& stood_for = outer->second;
  std::vector<std::pair<Expr*, Expr*>> dims{
      {type.packed_dim_left, type.packed_dim_right}};
  dims.insert(dims.end(), type.extra_packed_dims.begin(),
              type.extra_packed_dims.end());
  if (stood_for.packed_dim_left != nullptr)
    dims.emplace_back(stood_for.packed_dim_left, stood_for.packed_dim_right);
  dims.insert(dims.end(), stood_for.extra_packed_dims.begin(),
              stood_for.extra_packed_dims.end());
  stood_for.packed_dim_left = dims.front().first;
  stood_for.packed_dim_right = dims.front().second;
  stood_for.extra_packed_dims.assign(dims.begin() + 1, dims.end());
}

}  // namespace delta
