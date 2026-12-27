#include "elaborator/interface_port_typedef.h"

#include <algorithm>
#include <cstddef>
#include <functional>
#include <string_view>
#include <utility>

#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

const Expr* ConnectionOfPort(const ModuleItem& inst, size_t index,
                             std::string_view port) {
  auto named = std::ranges::find(inst.inst_ports, port,
                                 &std::pair<std::string_view, Expr*>::first);
  if (named != inst.inst_ports.end()) return named->second;
  const bool kPositional =
      index < inst.inst_ports.size() && inst.inst_ports[index].first.empty();
  return kPositional ? inst.inst_ports[index].second : nullptr;
}

std::string_view NamedInstance(const Expr* conn) {
  while (conn != nullptr && conn->kind != ExprKind::kIdentifier) {
    conn = conn->kind == ExprKind::kMemberAccess ? conn->lhs
           : conn->kind == ExprKind::kSelect     ? conn->base
                                                 : nullptr;
  }
  return conn != nullptr ? conn->text : std::string_view{};
}

bool IsForwardTypedef(const ModuleItem& item) {
  return item.typedef_type.kind == DataTypeKind::kImplicit &&
         item.typedef_type.type_ref_expr == nullptr;
}

}  // namespace

std::string_view InterfaceTypeOfPort(std::string_view port_name,
                                     const ModuleDecl& decl,
                                     const GenericPortInterfaces& generic) {
  auto port = std::ranges::find(decl.ports, port_name, &PortDecl::name);
  if (port != decl.ports.end() && !port->data_type.type_name.empty()) {
    return port->data_type.type_name;
  }
  auto it = generic.find(port_name);
  return it != generic.end() ? it->second : std::string_view{};
}

InterfacePortType InterfacePortTypedef(
    const ModuleItem& item, const ModuleDecl& decl,
    const GenericPortInterfaces& generic,
    const std::function<const ModuleDecl*(std::string_view)>& find_module) {
  InterfacePortType found;
  auto port =
      std::ranges::find(decl.ports, item.typedef_ifc_port, &PortDecl::name);
  if (port == decl.ports.end()) return found;
  found.port = &*port;
  const std::string_view kType =
      InterfaceTypeOfPort(item.typedef_ifc_port, decl, generic);
  if (kType.empty()) return found;
  found.iface = find_module(kType);
  if (found.iface == nullptr) return found;
  for (const ModuleItem* declared : found.iface->items) {
    if (declared->kind != ModuleItemKind::kTypedef ||
        declared->name != item.typedef_type.type_name)
      continue;
    found.typedef_item = declared;
    if (!IsForwardTypedef(*declared)) break;
  }
  return found;
}

GenericPortInterfaces GenericPortInterfacesOf(
    const ModuleItem& inst, const ModuleDecl& child,
    const std::function<std::string_view(std::string_view)>&
        interface_of_actual) {
  GenericPortInterfaces found;
  for (size_t i = 0; i < child.ports.size(); ++i) {
    const PortDecl& port = child.ports[i];
    if (!port.is_interface_port || !port.data_type.type_name.empty()) continue;
    const std::string_view kType = interface_of_actual(
        NamedInstance(ConnectionOfPort(inst, i, port.name)));
    if (!kType.empty()) found[port.name] = kType;
  }
  return found;
}

}  // namespace delta
