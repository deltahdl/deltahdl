#include <algorithm>
#include <cstddef>
#include <format>
#include <functional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_bind_scope.h"
#include "elaborator/elaborator_gen_block_interfaces.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/net_data_type.h"
#include "elaborator/port_expression.h"
#include "elaborator/property_instance.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static std::string_view SignalNettypeName(std::string_view name,
                                          const RtlirModule* mod) {
  for (const auto& n : mod->nets) {
    if (n.name == name) return n.nettype_name;
  }
  for (const RtlirPort& port : mod->ports) {
    if (port.Declares(name)) return port.nettype_name;
  }
  return {};
}

static std::string_view InternalPortNettype(
    const ModuleDecl* child_decl, std::string_view port_name,
    const std::unordered_map<std::string_view, std::string_view>&
        nettype_canonical) {
  for (const auto& port : child_decl->ports) {
    if (port.name != port_name) continue;
    if (port.data_type.kind != DataTypeKind::kNamed) break;
    auto it = nettype_canonical.find(NamedTypeKey(port.data_type));
    if (it != nettype_canonical.end()) return it->first;
    break;
  }
  return {};
}

static std::string_view NettypeBehind(const RtlirPort& port,
                                      const RtlirModule& child) {
  const Expr* inside = port.port_expr;
  if (inside->kind != ExprKind::kIdentifier) return {};
  return SignalNettypeName(inside->text, &child);
}

static bool ConnectsToNothingInside(const RtlirPort& port) {
  return port.port_expr == nullptr &&
         (port.is_explicit_named || port.name.empty());
}

static std::string OneSidedInoutMessage(const RtlirPortBinding& binding,
                                        std::string_view nettype,
                                        bool nettype_is_internal) {
  if (nettype_is_internal) {
    return std::format(
        "inout port '{}' of user-defined nettype '{}' is "
        "connected to no net of that nettype; a port with a "
        "nettype on one side only shall be an input or an "
        "output",
        binding.port_name, nettype);
  }
  return std::format(
      "user-defined nettype signal '{}' cannot connect to "
      "inout port '{}'",
      binding.connection->text, binding.port_name);
}

static void CheckOneSidedNettypePort(const PortBindCtx& ctx,
                                     const RtlirModuleInst& inst,
                                     const RtlirPortBinding& binding,
                                     std::string_view nettype,
                                     bool nettype_is_internal) {
  if (binding.direction == Direction::kInout) {
    ctx.diag.Error(ctx.item->loc,
                   OneSidedInoutMessage(binding, nettype, nettype_is_internal),
                   Subclause("23.3.3"));
    return;
  }
  const RtlirPort& port = inst.resolved->ports[binding.port_index];
  if (!PortAndSignalDiffer(port, binding.connection->text, ctx.parent_mod)) {
    return;
  }
  ctx.diag.Error(ctx.item->loc,
                 std::format("port '{}' joins user-defined nettype '{}' to a "
                             "connection whose data type does not match it",
                             binding.port_name, nettype),
                 Subclause("23.3.3"));
}

static std::string_view NettypeInside(
    const ModuleDecl* child_decl, const RtlirModule& child,
    const RtlirPortBinding& binding,
    const std::unordered_map<std::string_view, std::string_view>&
        nettype_canonical) {
  const RtlirPort& port = child.ports[binding.port_index];
  if (port.is_explicit_named) return NettypeBehind(port, child);
  return InternalPortNettype(child_decl, binding.port_name, nettype_canonical);
}

static void CheckMatchingNettypePorts(
    const PortBindCtx& ctx, const ModuleDecl* child_decl,
    const RtlirModuleInst& inst,
    const std::unordered_map<std::string_view, std::string_view>&
        nettype_canonical) {
  for (const auto& binding : inst.port_bindings) {
    const Expr* conn = binding.connection;
    if (!conn || conn->kind != ExprKind::kIdentifier) continue;

    if (ConnectsToNothingInside(inst.resolved->ports[binding.port_index])) {
      continue;
    }
    std::string_view internal_nettype =
        NettypeInside(child_decl, *inst.resolved, binding, nettype_canonical);
    std::string_view external_nettype =
        SignalNettypeName(conn->text, ctx.parent_mod);
    if (internal_nettype.empty() != external_nettype.empty()) {
      bool internal = !internal_nettype.empty();
      CheckOneSidedNettypePort(ctx, inst, binding,
                               internal ? internal_nettype : external_nettype,
                               internal);
      continue;
    }
    if (internal_nettype.empty()) continue;

    if (!NettypesMatch(internal_nettype, external_nettype, nettype_canonical)) {
      ctx.diag.Error(
          ctx.item->loc,
          std::format("port '{}' connects user-defined nettype '{}' on the "
                      "instance side to non-matching nettype '{}'; both sides "
                      "shall be the same nettype",
                      binding.port_name, internal_nettype, external_nettype),
          Subclause("23.3.3"));
    }
  }
}

static bool StandsForNet(const RtlirPort& port, std::string_view name) {
  if (!port.is_explicit_named) return port.name == name;
  return ObjectsNamedIn(port.port_expr) == std::vector{name};
}

static void RetypeNet(RtlirModule* parent_mod, std::string_view name,
                      NetType type) {
  const auto kNet = std::ranges::find(parent_mod->nets, name, &RtlirNet::name);
  if (kNet != parent_mod->nets.end()) {
    if (kNet->retyped_from == NetType::kNone)
      kNet->retyped_from = kNet->net_type;
    kNet->net_type = type;
  }
  for (RtlirPort& port : parent_mod->ports) {
    if (StandsForNet(port, name) && port.net_type != NetType::kNone)
      port.net_type = type;
  }
}

static void CollapseOneDissimilarNetType(
    RtlirModule* parent_mod, const std::vector<RtlirPort>& child_ports,
    const RtlirPortBinding& binding) {
  const Expr* conn = binding.connection;
  if (!conn || conn->kind != ExprKind::kIdentifier) return;

  const RtlirPort& port = child_ports[binding.port_index];

  NetType internal = port.net_type;
  NetType external = FindSignalNetType(conn->text, parent_mod);
  if (internal == NetType::kNone || external == NetType::kNone) return;
  if (internal == external) return;
  if (!DissimilarNetResultIsInternal(internal, external)) return;

  RetypeNet(parent_mod, conn->text, internal);
}

static void CollapseDissimilarNetTypes(RtlirModule* parent_mod,
                                       const RtlirModuleInst& inst) {
  for (const auto& binding : inst.port_bindings)
    CollapseOneDissimilarNetType(parent_mod, inst.resolved->ports, binding);
}

static void CollapseOneInterconnectNetType(
    RtlirModule* parent_mod, const std::vector<RtlirPort>& child_ports,
    const RtlirPortBinding& binding,
    const std::unordered_set<std::string_view>& interconnect_names) {
  const Expr* conn = binding.connection;
  if (!conn || conn->kind != ExprKind::kIdentifier) return;
  if (interconnect_names.count(conn->text) == 0) return;

  const RtlirPort& port = child_ports[binding.port_index];
  if (port.is_interconnect) return;

  NetType internal = port.net_type;
  if (internal == NetType::kNone) return;

  for (auto& net : parent_mod->nets) {
    if (net.name != conn->text) continue;
    net.net_type = MergedInterconnectNetType(net.net_type, internal);
    break;
  }
}

static void CollapseInterconnectNetTypes(
    RtlirModule* parent_mod, const RtlirModuleInst& inst,
    const std::unordered_set<std::string_view>& interconnect_names) {
  for (const auto& binding : inst.port_bindings)
    CollapseOneInterconnectNetType(parent_mod, inst.resolved->ports, binding,
                                   interconnect_names);
}

static void ReportRepeatedPortConnections(const ModuleItem* item,
                                          DiagEngine& diag) {
  std::unordered_set<std::string_view> seen;
  std::unordered_set<std::string_view> reported;
  for (const auto& [kName, kConn] : item->inst_ports) {
    if (kName.empty() || seen.insert(kName).second) continue;
    if (!reported.insert(kName).second) continue;
    diag.Error(item->loc,
               std::format("port '{}' of module '{}' is connected more than "
                           "once",
                           kName, item->inst_module),
               Subclause("23.3.2.2"));
  }
}

void Elaborator::BindPorts(RtlirModuleInst& inst, const ModuleItem* item,
                           RtlirModule* parent_mod,
                           const ModuleDecl* child_decl) {
  ReportRepeatedPortConnections(item, diag_);
  const auto& child_ports = inst.resolved->ports;

  const PortBindScope kScope{
      inst, item, parent_mod,
      inst.resolved->unconnected_drive != NetType::kWire,
      !item->inst_ports.empty() && item->inst_ports[0].first.empty()};
  inst.ports_by_name = !kScope.is_ordered;

  for (size_t i = 0; i < item->inst_ports.size(); ++i) {
    if (!BindExplicitPort(kScope, i)) break;
  }

  if (item->inst_wildcard) {
    BindWildcardPorts(kScope);
  } else {
    BindTrailingInputPorts(kScope);
  }
  if (inst.resolved->is_checker && !item->inst_in_procedure) {
    FillInferredCheckerDefaults(
        inst,
        {DefaultClockingEvent(parent_mod), parent_mod->default_disable_iff},
        arena_);
  }

  const std::function<const ModuleDecl*(std::string_view)> kFindModule =
      [&](std::string_view name) { return FindModuleInScope(name); };
  const ScopeMap kParams = BuildParamScope(parent_mod);
  const InterfaceActualScope kActualScope{module_decl_path_.back(),
                                          top_decls_,
                                          kFindModule,
                                          interface_inst_types_,
                                          interfaces_below_,
                                          kParams,
                                          arena_,
                                          diag_,
                                          item->loc};
  ResolveElementActuals(
      inst, {parent_mod->ports, interface_inst_types_, interfaces_below_,
             kParams, !item->inst_dims.empty(), arena_, diag_});
  ResolveGenBlockInterfaceActuals(inst, kActualScope);
  ResolveInstancePathActuals(inst, kActualScope);
  const PortBindCtx kPortCtx{diag_,
                             item,
                             parent_mod,
                             nettype_net_names_,
                             var_types_,
                             net_names_,
                             interconnect_names_,
                             interface_inst_types_,
                             interfaces_below_};
  CheckRefPortsConnected(diag_, child_ports, inst, item);
  CheckInterfacePortsConnected(kPortCtx, child_ports, inst);
  ValidateGenericPortModportAccess(child_decl, inst);
  CheckMatchingNettypePorts(kPortCtx, child_decl, inst, nettype_canonical_);

  CollapseDissimilarNetTypes(parent_mod, inst);

  CollapseInterconnectNetTypes(parent_mod, inst, interconnect_names_);
}

}  // namespace delta
