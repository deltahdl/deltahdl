#include <algorithm>
#include <cstddef>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "elaborator/type_ref_walks.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

static bool HeaderRefersToAType(const ClassDecl& cls) {
  return std::ranges::any_of(cls.param_types, [](const DataType& type) {
    return type.written_type_ref != nullptr;
  });
}

static std::vector<Expr*> HeaderUnpackedDims(const ClassDecl& cls,
                                             std::string_view name) {
  const auto kDims = cls.param_port_unpacked_dims.find(name);
  return kDims == cls.param_port_unpacked_dims.end() ? std::vector<Expr*>()
                                                     : kDims->second;
}

static DataType* TypeOfUntypedValue(const DataType& written, Expr* value,
                                    Arena& arena) {
  auto* type = arena.Create<DataType>(written);
  if (type->packed_dim_left == nullptr) {
    type->type_ref_expr = value;
  } else {
    type->kind = DataTypeKind::kLogic;
  }
  return type;
}

static std::vector<ProceduralLocal> ResolveHeaderTypeRefs(
    ClassDecl& cls, const TypeRefResolver& resolve_outer, Arena& arena) {
  std::vector<ProceduralLocal> values;
  const bool kRefers = HeaderRefersToAType(cls);
  for (std::size_t i = 0; i < cls.params.size(); ++i) {
    const auto& [kName, kValue] = cls.params[i];
    const SourceLoc kLoc = cls.param_port_locs[i];
    DataType* type = &cls.param_types[i];
    const bool kIsType = cls.type_param_names.contains(kName);
    const bool kUntyped = !kIsType && type->kind == DataTypeKind::kImplicit &&
                          type->type_ref_expr == nullptr;
    if (kUntyped && !kRefers) continue;
    if (kUntyped) type = TypeOfUntypedValue(*type, kValue, arena);
    std::vector<Expr*> dims = HeaderUnpackedDims(cls, kName);
    const std::size_t kWritten = dims.size();
    ResolveLocalTypeRef(*type, dims, kLoc, values, resolve_outer);
    ResolveLocalMemberTypeRefs(*type, kLoc, values, resolve_outer, arena);
    if (kIsType) continue;
    if (!kUntyped && dims.size() > kWritten)
      cls.param_port_unpacked_dims[kName] = dims;
    values.push_back(
        {kName, type, arena.Create<std::vector<Expr*>>(std::move(dims))});
  }
  return values;
}

std::vector<ProceduralLocal> ResolveClassHeaderTypeRefs(
    ClassDecl& cls, const TypeRefResolver& resolve_outer, Arena& arena) {
  std::vector<ProceduralLocal> values =
      ResolveHeaderTypeRefs(cls, resolve_outer, arena);
  const auto kResolve = [&](DataType& arg) {
    ResolveArgumentTypeRef(arg, cls.range.start, values, resolve_outer);
  };
  ResolveTypeRefArguments(cls.base_class_type_params, kResolve);
  for (auto* refs : {&cls.extends_interfaces, &cls.implements_types}) {
    for (InterfaceRef& ref : *refs)
      ResolveTypeRefArguments(ref.type_params, kResolve);
  }
  return values;
}

}  // namespace delta
