#include "elaborator/net_or_variable_type.h"

#include <algorithm>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/elaborator_items_internal.h"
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

static DeclaredValue PortValue(const RtlirPort& port, const ModuleDecl& decl) {
  const PortDecl& written =
      *std::ranges::find(decl.ports, port.declared_type,
                         [](const PortDecl& each) { return &each.data_type; });
  return DeclaredValue{OfLogicWhereImplicit(written.data_type),
                       written.unpacked_dims};
}

static DeclaredValue WrittenValue(const DataType& written,
                                  const std::vector<Expr*>* dims,
                                  bool is_signed) {
  DeclaredValue value{OfLogicWhereImplicit(written)};
  if (is_signed && IsIntegerVectorType(value.type.kind))
    value.type.is_signed = true;
  if (dims != nullptr) value.dims = *dims;
  return value;
}

std::optional<DeclaredValue> NetOrVariableValue(const RtlirModule& mod,
                                                std::string_view declared) {
  auto net = std::ranges::find(mod.nets, declared, &RtlirNet::name);
  if (net != mod.nets.end()) {
    if (net->written_type == nullptr)
      return DeclaredValue{TypeNameToDataType("logic")};
    return WrittenValue(*net->written_type, net->declared_unpacked_dims,
                        net->is_signed);
  }
  auto var = std::ranges::find(mod.variables, declared, &RtlirVariable::name);
  if (var != mod.variables.end()) {
    return WrittenValue(*var->written_type, var->declared_unpacked_dims,
                        var->is_signed);
  }
  auto port = std::ranges::find_if(mod.ports, [&](const RtlirPort& each) {
    return each.Declares(declared) || PortSelectsFrom(each, declared);
  });
  if (port == mod.ports.end() || port->is_interface_port) return std::nullopt;
  return PortValue(*port, *mod.decl);
}

std::optional<DataType> NetOrVariableType(const RtlirModule& mod,
                                          std::string_view declared) {
  std::optional<DeclaredValue> value = NetOrVariableValue(mod, declared);
  if (!value) return std::nullopt;
  return std::move(value->type);
}

}  // namespace delta
