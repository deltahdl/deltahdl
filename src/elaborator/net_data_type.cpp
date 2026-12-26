#include "elaborator/net_data_type.h"

#include <array>
#include <format>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/covergroup_variables.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/queue_dim.h"
#include "elaborator/std_package.h"
#include "elaborator/type_eval.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

constexpr std::array<std::string_view, 12> kAssocIndexKeywords = {
    "string", "int",   "integer", "byte", "shortint", "longint",
    "bit",    "logic", "reg",     "time", "chandle",  "event"};

}  // namespace

static TypedefMap::const_iterator FindTypedefEntry(const DataType& type,
                                                   const TypedefMap& typedefs) {
  if (!type.scope_name.empty()) {
    auto scoped = typedefs.find(NamedTypeKey(type));
    if (scoped != typedefs.end()) return scoped;
  }
  return typedefs.find(type.type_name);
}

static const DataType& EndOfTypedefs(const DataType& dtype,
                                     const TypedefMap& typedefs,
                                     std::vector<std::string_view>& names) {
  const std::vector<const DataType*> kChain = ChainOfTypes(
      dtype, [&typedefs, &names](const DataType& named) -> const DataType* {
        const auto kFound = FindTypedefEntry(named, typedefs);
        if (kFound == typedefs.end()) {
          names.push_back(named.type_name);
          return nullptr;
        }
        names.push_back(kFound->first);
        return &kFound->second;
      });
  return *kChain.back();
}

const DataType* FollowTypedefs(const DataType& dtype,
                               const TypedefMap& typedefs,
                               std::vector<std::string_view>& names) {
  const DataType& end = EndOfTypedefs(dtype, typedefs, names);
  return end.kind == DataTypeKind::kNamed ? nullptr : &end;
}

bool IsFixedSizeUnpackedDim(const Expr* dim, const TypeShapeTables& tables) {
  if (dim == nullptr) return false;
  if (dim->kind == ExprKind::kTypeRef) return false;
  if (dim->kind != ExprKind::kIdentifier) {
    const std::string kKey =
        ThroughTypedefPrefixes(ScopedTypeKey(dim), tables.typedefs);
    return tables.typedefs.count(kKey) == 0 &&
           tables.class_names.count(kKey) == 0;
  }
  if (IsQueueDim(dim) || dim->text == "*") return false;
  for (std::string_view keyword : kAssocIndexKeywords) {
    if (dim->text == keyword) return false;
  }
  return tables.typedefs.count(dim->text) == 0 &&
         tables.class_names.count(dim->text) == 0;
}

static bool AllFixedSize(const std::vector<Expr*>& dims,
                         const TypeShapeTables& tables) {
  for (const Expr* dim : dims) {
    if (!IsFixedSizeUnpackedDim(dim, tables)) return false;
  }
  return true;
}

void ValidateNetDeclaratorDims(const std::vector<Expr*>& dims,
                               const TypeShapeTables& tables, DiagEngine& diag,
                               SourceLoc loc) {
  if (AllFixedSize(dims, tables)) return;
  diag.Error(loc, "a net's unpacked dimension must be fixed-size",
             Subclause("6.7"));
}

bool TypedefDimsAreFixedSize(const DataType& dtype,
                             const TypeShapeTables& tables) {
  std::vector<std::string_view> names;
  FollowTypedefs(dtype, tables.typedefs, names);
  for (std::string_view name : names) {
    auto dims = tables.typedef_dims.find(name);
    if (dims != tables.typedef_dims.end() &&
        !AllFixedSize(dims->second, tables)) {
      return false;
    }
  }
  return true;
}

void ValidateNetTypedefDims(const DataType& dtype,
                            const TypeShapeTables& tables, DiagEngine& diag,
                            SourceLoc loc) {
  if (TypedefDimsAreFixedSize(dtype, tables)) return;
  diag.Error(loc, "net data type must be a fixed-size array",
             Subclause("6.7.1"));
}

static bool PackedTypeIs4State(const DataType& dtype,
                               const TypedefMap& typedefs);

static bool PackedMemberIs4State(const StructMember& m,
                                 const TypedefMap& typedefs) {
  if (m.nested_type != nullptr) {
    return PackedTypeIs4State(*m.nested_type, typedefs);
  }
  if (m.type_kind == DataTypeKind::kNamed) {
    const DataType* named = MemberNamedType(m, typedefs);
    return named == nullptr || PackedTypeIs4State(*named, typedefs);
  }
  return Is4stateType(m.type_kind);
}

static bool PackedTypeIs4State(const DataType& dtype,
                               const TypedefMap& typedefs) {
  std::vector<std::string_view> names;
  const DataType* type = FollowTypedefs(dtype, typedefs, names);
  if (type == nullptr) return true;
  if (type->kind == DataTypeKind::kStruct ||
      type->kind == DataTypeKind::kUnion) {
    for (const auto& m : type->struct_members) {
      if (PackedMemberIs4State(m, typedefs)) return true;
    }
    return type->struct_members.empty();
  }
  if (type->kind == DataTypeKind::kEnum) return Is4stateType(*type, typedefs);
  return Is4stateType(type->kind);
}

static bool NamesObjectType(const DataType& dtype, const NetTypeNames& names) {
  std::vector<std::string_view> path;
  const DataType& end = EndOfTypedefs(dtype, names.typedefs, path);
  return end.kind == DataTypeKind::kNamed && names.names_object_type(end);
}

static bool IsValidNetType(const DataType& dtype, const NetTypeNames& names);

static bool IsValidNetMember(const StructMember& m, const NetTypeNames& names) {
  if (m.nested_type != nullptr) return IsValidNetType(*m.nested_type, names);
  if (m.type_kind == DataTypeKind::kNamed) {
    const DataType* named = MemberNamedType(m, names.typedefs);
    return named != nullptr ? IsValidNetType(*named, names)
                            : !names.names_object_type(MemberWrittenType(m));
  }
  return Is4stateType(m.type_kind);
}

static bool UnpackedMembersAreValid(const DataType& dtype,
                                    const NetTypeNames& names) {
  for (const auto& m : dtype.struct_members) {
    if (!IsValidNetMember(m, names)) return false;
  }
  return true;
}

static bool IsUnpackedAggregate(const DataType& dtype) {
  return (dtype.kind == DataTypeKind::kStruct ||
          dtype.kind == DataTypeKind::kUnion) &&
         !dtype.is_packed && !dtype.is_soft;
}

static bool IsValidNetType(const DataType& dtype, const NetTypeNames& names) {
  if (NamesObjectType(dtype, names)) return false;
  std::vector<std::string_view> chain;
  const DataType* type = FollowTypedefs(dtype, names.typedefs, chain);
  if (type == nullptr) return true;
  if (IsUnpackedAggregate(*type)) return UnpackedMembersAreValid(*type, names);
  DataTypeKind k = type->kind;
  if (DataTypeToNetType(k) != NetType::kWire || k == DataTypeKind::kWire) {
    return true;
  }
  return PackedTypeIs4State(*type, names.typedefs);
}

void ValidateNetDataTypeIs4State(const DataType& dtype,
                                 const NetTypeNames& names, DiagEngine& diag,
                                 SourceLoc loc) {
  if (dtype.is_interconnect) return;
  std::vector<std::string_view> chain;
  const DataType* type = FollowTypedefs(dtype, names.typedefs, chain);
  if (type != nullptr && IsUnpackedAggregate(*type)) {
    if (!UnpackedMembersAreValid(*type, names)) {
      diag.Error(loc,
                 "unpacked struct/union net member must be a valid net "
                 "data type",
                 Subclause("6.7.1"));
    }
    return;
  }
  if (!IsValidNetType(dtype, names)) {
    diag.Error(loc, "net data type must be 4-state", Subclause("6.7.1"));
  }
}

static DataType PackageNetType(const DataType& type, const PackageDecl& pkg) {
  DataType scoped = InPackageScope(type, pkg);
  if (scoped.scope_name.empty() &&
      CovergroupNamed(pkg.items, scoped.type_name) != nullptr)
    scoped.scope_name = pkg.name;
  return scoped;
}

static bool NamesNettype(
    const DataType& type,
    const std::unordered_set<std::string_view>& nettype_names) {
  return type.kind == DataTypeKind::kNamed &&
         nettype_names.count(NamedTypeKey(type)) != 0;
}

void ReportUnitScopeNetDataTypes(
    const CompilationUnit& unit, const TypedefMap& typedefs,
    const std::unordered_set<std::string_view>& class_names,
    const std::unordered_set<std::string_view>& nettype_names,
    DiagEngine& diag) {
  const NetTypeNames kNames =
      ObjectAwareNetTypeNames(typedefs, class_names, nullptr, &unit);
  for (const ModuleItem* item : unit.cu_items) {
    if (item->kind == ModuleItemKind::kNetDecl &&
        !NamesNettype(item->data_type, nettype_names))
      ValidateNetDataTypeIs4State(item->data_type, kNames, diag, item->loc);
  }
  for (const PackageDecl* pkg : unit.packages) {
    for (const ModuleItem* item : pkg->items) {
      if (item->kind != ModuleItemKind::kNetDecl) continue;
      ValidateNetDataTypeIs4State(PackageNetType(item->data_type, *pkg), kNames,
                                  diag, item->loc);
    }
  }
}

static bool IsLegalNettypeElement(const DataType& type,
                                  const TypeShapeTables& tables);

static bool IsLegalNettypeMember(const StructMember& m,
                                 const TypeShapeTables& tables) {
  if (!AllFixedSize(m.unpacked_dims, tables)) return false;
  if (m.nested_type != nullptr) {
    return IsLegalNettypeElement(*m.nested_type, tables);
  }
  return IsLegalNettypeDataType(MemberWrittenType(m), tables);
}

static bool IsLegalNettypeElement(const DataType& type,
                                  const TypeShapeTables& tables) {
  switch (type.kind) {
    case DataTypeKind::kString:
    case DataTypeKind::kChandle:
    case DataTypeKind::kEvent:
    case DataTypeKind::kVoid:
    case DataTypeKind::kVirtualInterface:
      return false;
    default:
      break;
  }
  if (!IsUnpackedAggregate(type)) return true;
  for (const auto& m : type.struct_members) {
    if (!IsLegalNettypeMember(m, tables)) return false;
  }
  return true;
}

std::string NamedTypeKey(std::string_view scope, std::string_view name) {
  if (scope.empty()) return std::string(name);
  return std::string(scope) + "::" + std::string(name);
}

std::string NamedTypeKey(const DataType& type) { return TypeChainKey(type); }

static bool NamesStdClass(const DataType& type) {
  if (type.scope_name != "std") return false;
  std::optional<StdPackageMember> member =
      StdPackageMemberNamed(type.type_name);
  return member.has_value() &&
         KindOfStdPackageMember(*member) == StdPackageMemberKind::kClass;
}

NetTypeNames ObjectAwareNetTypeNames(
    const TypedefMap& typedefs,
    const std::unordered_set<std::string_view>& class_names,
    const RtlirModule* mod, const CompilationUnit* unit) {
  return {typedefs, [&class_names, mod, unit](const DataType& type) {
            return class_names.count(NamedTypeKey(type)) != 0 ||
                   NamesStdClass(type) ||
                   DeclaredCovergroup(type, mod, unit) != nullptr;
          }};
}

bool IsLegalNettypeDataType(const DataType& dtype,
                            const TypeShapeTables& tables) {
  for (const DataType* type : TypesInChain(dtype, tables.typedefs)) {
    if (type->kind != DataTypeKind::kNamed)
      return IsLegalNettypeElement(*type, tables);
    const std::string kKey = NamedTypeKey(*type);
    if (tables.class_names.count(kKey) != 0 || NamesStdClass(*type))
      return false;
    auto dims = tables.typedef_dims.find(kKey);
    if (dims != tables.typedef_dims.end() &&
        !AllFixedSize(dims->second, tables))
      return false;
  }
  return true;
}

static bool NamesCovergroup(
    const DataType& dtype, const TypedefMap& typedefs,
    const std::function<bool(std::string_view)>& names_covergroup) {
  if (!names_covergroup) return false;
  std::vector<std::string_view> names;
  if (FollowTypedefs(dtype, typedefs, names) != nullptr || names.empty())
    return false;
  return names_covergroup(names.back());
}

void ReportIllegalNettypeDataType(
    const ModuleItem& nettype, const TypeShapeTables& tables, DiagEngine& diag,
    const std::function<bool(std::string_view)>& names_covergroup) {
  if (IsLegalNettypeDataType(nettype.typedef_type, tables) &&
      !NamesCovergroup(nettype.typedef_type, tables.typedefs, names_covergroup))
    return;
  diag.Error(nettype.loc,
             std::format("data type of user-defined nettype '{}' is not a "
                         "legal nettype data type",
                         nettype.name),
             Subclause("6.6.7"));
}

}  // namespace delta
