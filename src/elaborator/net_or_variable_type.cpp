#include "elaborator/net_or_variable_type.h"

#include <algorithm>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/expression_self_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

DataType OfLogicWhereImplicit(DataType type) {
  if (type.kind == DataTypeKind::kImplicit || IsNetTypeKind(type.kind))
    type.kind = DataTypeKind::kLogic;
  return type;
}

static std::optional<DeclaredValue> PortNetValue(std::string_view name,
                                                 const ModuleDecl* decl) {
  auto port = std::ranges::find(decl->ports, name, &PortDecl::name);
  if (port == decl->ports.end()) return std::nullopt;
  return DeclaredValue{OfLogicWhereImplicit(port->data_type),
                       port->unpacked_dims};
}

static DeclaredValue WrittenValue(const DataType& written,
                                  const std::vector<Expr*>* dims) {
  DeclaredValue value{OfLogicWhereImplicit(written)};
  if (dims != nullptr) value.dims = *dims;
  return value;
}

std::optional<DeclaredValue> NetOrVariableValue(const RtlirModule& mod,
                                                std::string_view declared) {
  auto net = std::ranges::find(mod.nets, declared, &RtlirNet::name);
  if (net != mod.nets.end()) {
    if (net->written_type == nullptr) return PortNetValue(declared, mod.decl);
    return WrittenValue(*net->written_type, net->declared_unpacked_dims);
  }
  auto var = std::ranges::find(mod.variables, declared, &RtlirVariable::name);
  if (var != mod.variables.end()) {
    if (var->written_type == nullptr) return std::nullopt;
    return WrittenValue(*var->written_type, var->declared_unpacked_dims);
  }
  auto port = std::ranges::find(mod.ports, declared, &RtlirPort::name);
  if (port == mod.ports.end() || port->is_interface_port) return std::nullopt;
  return PortNetValue(declared, mod.decl);
}

std::optional<DataType> NetOrVariableType(const RtlirModule& mod,
                                          std::string_view declared) {
  std::optional<DeclaredValue> value = NetOrVariableValue(mod, declared);
  if (!value) return std::nullopt;
  return std::move(value->type);
}

}  // namespace delta
