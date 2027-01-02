#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/declared_constness.h"
#include "elaborator/design_name_lookup.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_bind_scope.h"
#include "elaborator/elaborator_gen_block_interfaces.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/implicit_port_target.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "elaborator/unit_scope_order.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

DataTypeKind NormalizeForCompatibility(DataTypeKind kind) {
  switch (kind) {
    case DataTypeKind::kWire:
    case DataTypeKind::kTri:
    case DataTypeKind::kWand:
    case DataTypeKind::kTriand:
    case DataTypeKind::kWor:
    case DataTypeKind::kTrior:
    case DataTypeKind::kTri0:
    case DataTypeKind::kTri1:
    case DataTypeKind::kTrireg:
    case DataTypeKind::kSupply0:
    case DataTypeKind::kSupply1:
    case DataTypeKind::kUwire:
      return DataTypeKind::kLogic;
    default:
      return kind;
  }
}

bool DissimilarNetTypeRequiresWarning(NetType internal, NetType external) {
  static constexpr bool kWarnTable[9][9] = {
      {false, false, false, false, false, false, false, false, false},
      {false, false, true, true, true, true, true, false, false},
      {false, true, false, true, true, true, true, false, false},
      {false, true, true, false, false, false, true, false, false},
      {false, true, true, false, false, true, true, false, false},
      {false, true, true, false, true, false, true, false, false},
      {false, true, true, true, true, true, false, false, false},
      {false, false, false, false, false, false, false, false, true},
      {false, false, false, false, false, false, false, true, false},
  };
  int ig = NetTypeGroup(internal);
  int eg = NetTypeGroup(external);
  if (eg < 0) return false;
  return kWarnTable[ig][eg];
}

Expr* MakePullExprIn(Arena& arena, NetType drive) {
  auto* expr = arena.Create<Expr>();
  expr->kind = ExprKind::kIntegerLiteral;
  expr->int_val = (drive == NetType::kTri1) ? 1 : 0;
  return expr;
}

Expr* MakeHighZExprIn(Arena& arena) {
  auto* expr = arena.Create<Expr>();
  expr->kind = ExprKind::kUnbasedUnsizedLiteral;
  expr->text = "'z";
  return expr;
}

Expr* DefaultInputConnection(Arena& arena, const RtlirPort& port, bool has_pull,
                             NetType drive) {
  if (has_pull) return MakePullExprIn(arena, drive);
  if (!port.is_var) return MakeHighZExprIn(arena);
  return nullptr;
}

bool PortExplicitlyConnected(
    const std::vector<std::pair<std::string_view, Expr*>>& inst_ports,
    std::string_view port_name) {
  for (const auto& [kPname, k_] : inst_ports)
    if (kPname == port_name) return true;
  return false;
}

}  // namespace

Expr* Elaborator::MakePullExpr(NetType drive) {
  return MakePullExprIn(arena_, drive);
}

Expr* Elaborator::MakeHighZExpr() { return MakeHighZExprIn(arena_); }

namespace {

struct IdentConnection {
  Direction direction;
  std::string_view conn_name;
  std::string_view port_name;
  bool is_var;
};

void CheckImplicitConnectionTypes(const PortBindCtx& ctx, bool is_wildcard,
                                  const ImplicitPortTarget& target,
                                  const RtlirPort& port) {
  ReportNonEquivalentImplicitConnection(ctx.diag, ctx.item->loc, is_wildcard,
                                        port, target.type);

  const NetType kPortNet = port.declared_net_type;
  if (kPortNet == NetType::kNone || kPortNet == NetType::kInterconnect) return;
  NetType snet = FindSignalNetType(target.stored, ctx.parent_mod);
  bool declared_interconnect =
      ctx.interconnect_names.count(port.name) != 0 || port.is_interconnect;
  if (snet != NetType::kNone && snet != NetType::kInterconnect &&
      !declared_interconnect &&
      DissimilarNetTypeRequiresWarning(kPortNet, snet)) {
    ctx.diag.Error(ctx.item->loc,
                   std::format("implicit {} port connection '.{}' between "
                               "dissimilar net types",
                               is_wildcard ? ".*" : "named", port.name),
                   Subclause(is_wildcard ? "23.3.2.4" : "23.3.2.3"));
  }
}

void ReportWildcardMeetsUnnamedPort(const PortBindScope& scope,
                                    const RtlirPort& port, DiagEngine& diag) {
  const RtlirModuleInst& inst = scope.inst;
  diag.Error(
      scope.item->loc,
      std::format("implicit .* port connection cannot reach port {} "
                  "of module '{}', which has no name",
                  &port - inst.resolved->ports.data() + 1, inst.module_name),
      Subclause("23.2.2.1"));
}

void ReportWildcardMeetsNoSignal(const PortBindScope& scope,
                                 const RtlirPort& port, DiagEngine& diag) {
  diag.Error(scope.item->loc,
             std::format("implicit .* port connection cannot connect port "
                         "'{0}' of module '{1}', since the instantiating scope "
                         "declares '{0}' as something that is no signal",
                         port.name, scope.inst.module_name),
             Subclause("23.3.2.4"));
}

void ReportWildcardFindsNothing(const PortBindScope& scope,
                                const RtlirPort& port, DiagEngine& diag) {
  diag.Error(scope.item->loc,
             std::format("implicit .* port connection finds no declaration of "
                         "'{}' in the instantiating scope, and the port of "
                         "module '{}' has no default value",
                         port.name, scope.inst.module_name),
             Subclause("23.3.2.4"));
}

void CheckExplicitNamedPortNetTypes(const PortBindCtx& ctx, bool is_implicit,
                                    const Expr* conn_expr,
                                    const RtlirPort* port_it,
                                    std::string_view binding_port_name) {
  if (is_implicit || !conn_expr || conn_expr->kind != ExprKind::kIdentifier) {
    return;
  }
  const NetType kPortNet = port_it->declared_net_type;
  if (kPortNet == NetType::kNone || kPortNet == NetType::kInterconnect) return;
  NetType snet = FindSignalNetType(conn_expr->text, ctx.parent_mod);
  if (snet != NetType::kNone && snet != kPortNet &&
      DissimilarNetTypeRequiresWarning(kPortNet, snet)) {
    ctx.diag.Warning(ctx.item->loc,
                     std::format("port '{}' connected between dissimilar "
                                 "net types",
                                 binding_port_name),
                     Subclause("23.3.3.7"));
  }
}

void CheckOneInterfacePortConnected(const PortBindCtx& ctx,
                                    const RtlirPort& port,
                                    const RtlirModuleInst& inst) {
  Expr* conn = nullptr;
  for (const auto& binding : inst.port_bindings) {
    if (binding.port_name == port.name) {
      if (binding.refused_actual) return;
      conn = binding.connection;
      break;
    }
  }
  if (!conn) {
    if (ctx.item->inst_wildcard && port.interface_type_name.empty()) return;
    ctx.diag.Error(ctx.item->loc,
                   std::format("interface port '{}' of module '{}' cannot be "
                               "left unconnected",
                               port.name, inst.module_name),
                   Subclause("23.3.3.4"));
    return;
  }
  std::string_view conn_name = ConnectedInterfaceName(conn);

  bool found = false;
  std::string_view conn_ifc_type =
      conn_name.empty() ? std::string_view{}
                        : ResolveConnectedInterfaceType(ctx, conn, found);
  if (conn_name.empty() || !found) {
    ctx.diag.Error(ctx.item->loc,
                   std::format("interface port '{}' must be connected to an "
                               "interface instance or interface port",
                               port.name),
                   Subclause("23.3.3.4"));
    return;
  }

  if (!port.interface_type_name.empty() && !conn_ifc_type.empty() &&
      port.interface_type_name != conn_ifc_type) {
    ctx.diag.Error(
        ctx.item->loc,
        std::format("interface port '{}' requires interface type '{}' "
                    "but is connected to instance of type '{}'",
                    port.name, port.interface_type_name, conn_ifc_type),
        Subclause("23.3.3.4"));
  }
}

bool ConnectsToInterconnect(
    std::string_view conn_name,
    const std::unordered_set<std::string_view>& interconnect_names,
    const RtlirModule* parent_mod) {
  if (interconnect_names.count(conn_name)) return true;
  for (const auto& p : parent_mod->ports)
    if (p.Declares(conn_name) && p.is_interconnect) return true;
  return false;
}

void CheckDirectionalConnectionLegality(const PortBindCtx& ctx,
                                        const IdentConnection& conn) {
  DiagEngine& diag = ctx.diag;
  SourceLoc loc = ctx.item->loc;
  auto cn = conn.conn_name;
  auto pn = conn.port_name;
  if (conn.direction == Direction::kInout)
    ReportVariableOnInout(ctx, cn, pn, conn.is_var);
  if (conn.direction == Direction::kRef && ctx.net_names.count(cn)) {
    diag.Error(loc,
               std::format("net '{}' cannot be connected to ref port "
                           "'{}'; ref port requires a variable",
                           cn, pn),
               Subclause("23.3.3.2"));
  }
  if (conn.is_var &&
      ConnectsToInterconnect(cn, ctx.interconnect_names, ctx.parent_mod)) {
    diag.Error(loc,
               std::format("port variable '{}' cannot be connected to "
                           "interconnect '{}'",
                           pn, cn),
               Subclause("23.3.3.2"));
  }
}

static DataTypeKind ConnectedSignalKind(const PortBindCtx& ctx,
                                        std::string_view name) {
  auto vt = ctx.var_types.find(name);
  if (vt != ctx.var_types.end()) return NormalizeForCompatibility(vt->second);
  if (!ctx.net_names.contains(name)) return DataTypeKind::kImplicit;
  auto port = std::ranges::find_if(
      ctx.parent_mod->ports,
      [name](const RtlirPort& each) { return each.Declares(name); });
  const bool kOfANamedType = port != ctx.parent_mod->ports.end() &&
                             port->type_kind == DataTypeKind::kNamed;
  return kOfANamedType ? DataTypeKind::kNamed : DataTypeKind::kLogic;
}

static void CheckExplicitConnAssignCompatible(
    const PortBindCtx& ctx, const Expr* conn_expr, const RtlirPort& port,
    std::string_view binding_port_name) {
  DataTypeKind port_kind = NormalizeForCompatibility(port.type_kind);
  if (port_kind == DataTypeKind::kImplicit ||
      port_kind == DataTypeKind::kNamed ||
      ctx.nettype_net_names.count(conn_expr->text) != 0 ||
      (ctx.child_is_checker && port_kind == DataTypeKind::kEvent))
    return;
  DataTypeKind sig_kind = ConnectedSignalKind(ctx, conn_expr->text);
  if (sig_kind == DataTypeKind::kImplicit || sig_kind == DataTypeKind::kNamed)
    return;
  DataType port_dt{};
  port_dt.kind = port_kind;
  DataType sig_dt{};
  sig_dt.kind = sig_kind;
  const bool kOutput = port.direction == Direction::kOutput;
  const DataType& source = kOutput ? port_dt : sig_dt;
  const DataType& sink = kOutput ? sig_dt : port_dt;
  if (!IsAssignmentCompatible(source, sink)) {
    ctx.diag.Error(ctx.item->loc,
                   std::format("port connection type is not assignment "
                               "compatible with port '{}'",
                               binding_port_name),
                   Subclause("23.3.3"));
  }
}

static void CheckExplicitRefPortEquivalence(
    const PortBindCtx& ctx, const Expr* conn_expr, const RtlirPort& port,
    std::string_view binding_port_name) {
  if (port.direction != Direction::kRef ||
      ctx.net_names.count(conn_expr->text) != 0)
    return;
  uint32_t sig_width = FindSignalWidth(conn_expr->text, ctx.parent_mod);
  if (sig_width != 0 && sig_width != port.width) {
    ctx.diag.Error(ctx.item->loc,
                   std::format("ref port '{}' requires an equivalent variable "
                               "data type (port width {}, connection width {})",
                               binding_port_name, port.width, sig_width),
                   Subclause("23.3.3.2"));
  }
}

void CheckExplicitIdentifierConnection(const PortBindCtx& ctx,
                                       const Expr* conn_expr,
                                       const RtlirPort& port,
                                       std::string_view binding_port_name) {
  CheckExplicitConnAssignCompatible(ctx, conn_expr, port, binding_port_name);
  CheckExplicitRefPortEquivalence(ctx, conn_expr, port, binding_port_name);
  CheckDirectionalConnectionLegality(
      ctx, IdentConnection{port.direction, conn_expr->text, binding_port_name,
                           port.is_var});
}

bool ConnectionHasReplication(const Expr* e) {
  if (e->kind == ExprKind::kReplicate) return true;
  if (e->kind == ExprKind::kConcatenation) {
    for (const auto* el : e->elements)
      if (ConnectionHasReplication(el)) return true;
  }
  return false;
}

}  // namespace

int NetTypeGroup(NetType t) {
  switch (t) {
    case NetType::kWire:
    case NetType::kTri:
      return 0;
    case NetType::kWand:
    case NetType::kTriand:
      return 1;
    case NetType::kWor:
    case NetType::kTrior:
      return 2;
    case NetType::kTrireg:
      return 3;
    case NetType::kTri0:
      return 4;
    case NetType::kTri1:
      return 5;
    case NetType::kUwire:
      return 6;
    case NetType::kSupply0:
      return 7;
    case NetType::kSupply1:
      return 8;
    default:
      return -1;
  }
}

bool DissimilarNetResultIsInternal(NetType internal, NetType external) {
  static constexpr bool kInternalWinsTable[9][9] = {
      {false, false, false, false, false, false, false, false, false},
      {true, false, false, false, false, false, false, false, false},
      {true, false, false, false, false, false, false, false, false},
      {true, false, false, false, false, false, false, false, false},
      {true, false, false, true, false, false, false, false, false},
      {true, false, false, true, false, false, false, false, false},
      {true, true, true, true, true, true, false, false, false},
      {true, true, true, true, true, true, true, false, false},
      {true, true, true, true, true, true, true, false, false},
  };
  int ig = NetTypeGroup(internal);
  int eg = NetTypeGroup(external);
  if (ig < 0 || eg < 0) return false;
  return kInternalWinsTable[ig][eg];
}

void CheckRefPortsConnected(DiagEngine& diag,
                            const std::vector<RtlirPort>& child_ports,
                            const RtlirModuleInst& inst,
                            const ModuleItem* item) {
  for (const auto& port : child_ports) {
    if (port.direction != Direction::kRef) continue;
    bool connected = false;
    for (const auto& binding : inst.port_bindings) {
      if (binding.port_name == port.name && binding.connection) {
        connected = true;
        break;
      }
    }
    if (!connected) {
      diag.Error(item->loc,
                 std::format("ref port '{}' of module '{}' cannot be "
                             "left unconnected",
                             port.name, inst.module_name),
                 Subclause("23.3.3.2"));
    }
  }
}

std::string_view ConnectedInterfaceName(const Expr* conn) {
  if (conn == nullptr) return {};
  const Expr* named = conn->kind == ExprKind::kMemberAccess ? conn->lhs : conn;
  while (named->kind == ExprKind::kSelect && named->index_end == nullptr) {
    named = named->base;
  }
  return named->kind == ExprKind::kIdentifier ? named->text
                                              : std::string_view{};
}

std::string_view ResolveConnectedInterfaceType(const PortBindCtx& ctx,
                                               const Expr* conn, bool& found) {
  std::string_view conn_name = ConnectedInterfaceName(conn);
  const bool kIsBelow = conn->kind != ExprKind::kMemberAccess &&
                        ctx.interfaces_below.contains(conn_name);
  auto iit = ctx.interface_inst_types.find(conn_name);
  if (iit != ctx.interface_inst_types.end() && !kIsBelow) {
    found = true;
    return iit->second;
  }
  for (const auto& pp : ctx.parent_mod->ports) {
    if (pp.name == conn_name && pp.is_interface_port) {
      found = true;
      return pp.interface_type_name;
    }
  }
  found = false;
  return {};
}

void CheckInterfacePortsConnected(const PortBindCtx& ctx,
                                  const std::vector<RtlirPort>& child_ports,
                                  const RtlirModuleInst& inst) {
  for (const auto& port : child_ports) {
    if (!port.is_interface_port) continue;
    CheckOneInterfacePortConnected(ctx, port, inst);
  }
}

void Elaborator::CheckPortModportConsistency(const PortBindScope& scope,
                                             const RtlirPortBinding& binding,
                                             const Expr* conn_expr,
                                             const RtlirPort* child_port) {
  if (!child_port->is_interface_port || !conn_expr ||
      conn_expr->kind != ExprKind::kMemberAccess ||
      ConnectedInterfaceName(conn_expr).empty()) {
    return;
  }
  auto header_modport = child_port->declared_type->modport_name;
  auto connection_modport = conn_expr->rhs->text;
  if (!header_modport.empty() && header_modport != connection_modport) {
    diag_.Error(
        scope.item->loc,
        std::format("interface port '{}' selects modport '{}' in the module "
                    "header but '{}' in the instance connection; both shall "
                    "name the same modport",
                    binding.port_name, header_modport, connection_modport),
        Subclause("25.5"));
  }
}

void Elaborator::PrepareExplicitConnNet(const PortBindScope& scope,
                                        const ExplicitPortBind& bind) {
  const Expr* conn_expr = bind.conn_expr;
  if (scope.inst.is_bound && !bind.is_implicit) {
    SettleNamesOfABind(scope, bind);
    return;
  }
  if (!conn_expr || conn_expr->kind != ExprKind::kIdentifier) return;
  bool names_interface =
      !FindBlockInterface(conn_expr->text, gen_prefix_scopes_,
                          interface_inst_types_, interfaces_below_)
           .empty();
  if (bind.is_implicit) {
    if (!bind.target.Found() && !names_interface) {
      diag_.Error(
          scope.item->loc,
          std::format("implicit named port connection '.{}' requires "
                      "signal '{}' to be declared in the instantiating scope",
                      bind.port_name, conn_expr->text),
          Subclause("23.3.2.3"));
    }
  } else if (!names_interface && !scope.item->inst_in_procedure) {
    MaybeCreateImplicitNet(conn_expr->text, scope.item->loc, scope.parent_mod);
  }
}

bool Elaborator::IsInReachOfTheTarget(const PortBindScope& scope,
                                      std::string_view name) {
  const SourceLoc kEnd = scope.parent_mod->decl->range.end;
  return TargetSeen(scope, name, ImportsSeen::kAll).Found() ||
         UnitDeclaresData(unit_, name, kEnd) ||
         UnitDeclaresConstant(unit_, name, kEnd);
}

static bool DeclaresLet(const RtlirModule& mod, std::string_view name) {
  return std::ranges::contains(mod.let_decls, name, &ModuleItem::name);
}

void Elaborator::SettleNamesOfABind(const PortBindScope& scope,
                                    const ExplicitPortBind& bind) {
  std::vector<const Expr*> names;
  CollectBareIdents(bind.conn_expr, names);
  for (const Expr* name : names) {
    if (!FindBlockInterface(name->text, gen_prefix_scopes_,
                            interface_inst_types_, interfaces_below_)
             .empty()) {
      continue;
    }
    const ImplicitPortTarget kTarget =
        TargetSeen(scope, name->text, ImportsSeen::kClaimedByTheTarget);
    if (kTarget.Found()) continue;
    const bool kIsNoSignal = MeetsNoSignal(scope, name->text, kTarget);
    if (kIsNoSignal && (name != bind.conn_expr ||
                        DeclaresLet(*scope.parent_mod, name->text))) {
      continue;
    }
    if (!kIsNoSignal && !IsInReachOfTheTarget(scope, name->text)) {
      CreateImplicitNet(name->text, scope.item->loc, scope.parent_mod);
      continue;
    }
    diag_.Error(scope.item->loc,
                std::format("bind port connection '{}' references undeclared "
                            "signal '{}' in target scope '{}'",
                            bind.port_name, name->text, scope.parent_mod->name),
                Subclause("23.11"));
  }
}

const RtlirPort* FindConnectedPort(const RtlirModuleInst& inst,
                                   const ModuleItem* item, size_t index,
                                   DiagEngine& diag) {
  const auto& child_ports = inst.resolved->ports;
  if (!inst.ports_by_name) {
    if (index < child_ports.size()) return &child_ports[index];
    diag.Warning(item->loc,
                 std::format("too many ordered port connections for module '{}'"
                             " (expected {}, got {})",
                             inst.module_name, child_ports.size(),
                             item->inst_ports.size()),
                 Subclause("23.3.2.1"));
    return nullptr;
  }
  const std::string_view kPortName = item->inst_ports[index].first;
  auto it = std::ranges::find(child_ports, kPortName, &RtlirPort::name);
  if (it != child_ports.end()) return &*it;
  diag.Error(item->loc,
             std::format("port '{}' not found on module '{}'", kPortName,
                         inst.module_name),
             Subclause("23.3.2.2"));
  return nullptr;
}

static std::size_t IndexOfPort(const RtlirModuleInst& inst,
                               const RtlirPort& port) {
  return static_cast<std::size_t>(&port - inst.resolved->ports.data());
}

bool Elaborator::ResolveExplicitTarget(const PortBindScope& scope, size_t index,
                                       ExplicitPortBind& bind) {
  RtlirModuleInst& inst = scope.inst;
  const ModuleItem* item = scope.item;
  RtlirPortBinding& binding = bind.binding;

  const PortBindCtx kPortCtx{diag_,
                             item,
                             scope.parent_mod,
                             nettype_net_names_,
                             var_types_,
                             net_names_,
                             interconnect_names_,
                             interface_inst_types_,
                             interfaces_below_};

  const RtlirPort* port = FindConnectedPort(inst, item, index, diag_);
  if (port == nullptr) return false;
  bind.child_port = port;
  binding.port_name = port->name;
  binding.port_index = IndexOfPort(inst, *port);
  if (bind.is_implicit && port->is_interface_port &&
      port->interface_type_name.empty()) {
    diag_.Error(item->loc,
                std::format("implicit .{} port connection cannot reference "
                            "generic interface port '{}' of module '{}'",
                            bind.port_name, port->name, inst.module_name),
                Subclause("25.3.3"));
  }

  binding.direction = port->direction;
  binding.width = port->width;
  binding.port_expr = port->port_expr;
  if (bind.is_implicit) {
    CheckImplicitConnectionTypes(kPortCtx, false, bind.target, *port);
  }
  CheckExplicitNamedPortNetTypes(kPortCtx, bind.is_implicit, bind.conn_expr,
                                 port, binding.port_name);
  return true;
}

static bool IsPositionalLvaluePattern(const Expr* pattern) {
  if (!pattern->pattern_keys.empty()) return false;
  return std::ranges::all_of(pattern->elements, [](const Expr* item) {
    return item->kind == ExprKind::kIdentifier ||
           item->kind == ExprKind::kSelect ||
           item->kind == ExprKind::kMemberAccess ||
           item->kind == ExprKind::kConcatenation;
  });
}

static bool IllegalPatternPortConnection(const Expr* conn_expr,
                                         Direction direction,
                                         const RtlirPort* port) {
  if (conn_expr->kind != ExprKind::kAssignmentPattern) return false;
  bool aggregate = port->data_kind == DataTypeKind::kStruct ||
                   port->data_kind == DataTypeKind::kUnion ||
                   port->num_unpacked_dims > 0 || port->type_is_array;
  if (direction == Direction::kInput) return !aggregate;
  return direction != Direction::kOutput || !aggregate ||
         !IsPositionalLvaluePattern(conn_expr);
}

static void CheckExplicitIdentifierOrInterfacePort(const PortBindCtx& ctx,
                                                   const Expr* conn_expr,
                                                   const RtlirPort* port,
                                                   std::string_view port_name) {
  if (!conn_expr || port->is_interface_port) return;
  if (conn_expr->kind == ExprKind::kIdentifier) {
    CheckExplicitIdentifierConnection(ctx, conn_expr, *port, port_name);
  } else {
    CheckInoutConnectionParts(ctx, conn_expr, *port, port_name);
  }
}

void Elaborator::CheckExplicitConnLegality(const PortBindScope& scope,
                                           const ExplicitPortBind& bind) {
  const Expr* conn_expr = bind.conn_expr;
  const RtlirPortBinding& binding = bind.binding;
  const RtlirPort* port = bind.child_port;

  const PortBindCtx kPortCtx{diag_,
                             scope.item,
                             scope.parent_mod,
                             nettype_net_names_,
                             var_types_,
                             net_names_,
                             interconnect_names_,
                             interface_inst_types_,
                             interfaces_below_,
                             scope.inst.resolved->is_checker};

  CheckExplicitIdentifierOrInterfacePort(kPortCtx, conn_expr, port,
                                         binding.port_name);

  if (conn_expr && binding.direction != Direction::kInput &&
      ConnectionHasReplication(conn_expr)) {
    diag_.Error(conn_expr->range.start,
                "replication shall not appear in an output or inout "
                "port connection",
                Subclause("11.4.12.1"));
  }

  if (conn_expr &&
      IllegalPatternPortConnection(conn_expr, binding.direction, port)) {
    diag_.Error(conn_expr->range.start,
                "an assignment pattern cannot be connected to this port",
                Subclause("10.8"));
  } else if (conn_expr &&
             port->unpacked_dim_sizes.size() == port->num_unpacked_dims) {
    const ScopeMap kPortConstants = BuildParamScope(scope.inst.resolved);
    const ScopeMap kConstants = BuildParamScope(scope.parent_mod);
    ArrayPatternCheck{{typedefs_, td_array_dims_, class_names_},
                      var_types_,
                      {kPortConstants, kConstants},
                      diag_}
        .CheckSized(conn_expr, *port->declared_type, port->unpacked_dims,
                    conn_expr->range.start);
  }

  if (conn_expr && binding.direction != Direction::kInput &&
      binding.direction != Direction::kRef && !port->is_interface_port) {
    RecordOutputPortDrivenVariables(conn_expr, scope.item->loc);
  }
}

void Elaborator::RecordOutputPortDrivenVariables(const Expr* conn_expr,
                                                 SourceLoc loc) {
  std::vector<const Expr*> worklist{conn_expr};
  while (!worklist.empty()) {
    const Expr* e = worklist.back();
    worklist.pop_back();
    if (e->kind == ExprKind::kConcatenation ||
        e->kind == ExprKind::kAssignmentPattern) {
      for (const Expr* el : e->elements) worklist.push_back(el);
      continue;
    }
    if (e->kind == ExprKind::kIdentifier)
      RecordOutputPortVariable(e->text, loc);
  }
}

void Elaborator::RecordOutputPortVariable(std::string_view name,
                                          SourceLoc loc) {
  if (NamesNet(name, loc)) return;
  const std::string_view kDeclared =
      DeclaredScopedName(name, gen_prefix_scopes_, declared_names_);
  if (!output_port_targets_.emplace(kDeclared, loc).second) {
    diag_.Error(loc,
                std::format("variable '{}' driven by multiple outputs", name),
                Subclause("23.3.3.2"));
  }
  ReportOutputPortMixtures(kDeclared, name);
}

void Elaborator::SynthesizeExplicitDefault(const PortBindScope& scope,
                                           ExplicitPortBind& bind) {
  RtlirPortBinding& binding = bind.binding;
  const RtlirPort* port = bind.child_port;
  if (binding.direction != Direction::kInput) return;
  binding.unconnected = binding.connection == nullptr;

  if (scope.is_ordered && !binding.connection && port->default_value) {
    binding.connection = port->default_value;
    binding.takes_default = true;
  }
  if (scope.has_pull && !binding.connection) {
    binding.connection = MakePullExpr(scope.inst.resolved->unconnected_drive);
  }
  if (!binding.connection && !port->is_var) {
    binding.connection = MakeHighZExpr();
  }
}

static std::string_view NameOfConnectedPort(const PortBindScope& scope,
                                            size_t index) {
  const std::string_view kWritten = scope.item->inst_ports[index].first;
  const auto& ports = scope.inst.resolved->ports;
  return kWritten.empty() && index < ports.size() ? ports[index].name
                                                  : kWritten;
}

bool Elaborator::BindExplicitPort(const PortBindScope& scope, size_t index) {
  const ModuleItem* item = scope.item;
  auto& [kPortName, kConnExpr] = item->inst_ports[index];

  RtlirPortBinding binding;
  binding.connection = kConnExpr;
  const bool kIsImplicit = item->inst_ports_implicit[index];
  ExplicitPortBind bind{binding,
                        kConnExpr,
                        NameOfConnectedPort(scope, index),
                        nullptr,
                        kIsImplicit,
                        kIsImplicit ? TargetNamed(scope, kPortName, false)
                                    : ImplicitPortTarget{}};

  PrepareExplicitConnNet(scope, bind);
  if (!ResolveExplicitTarget(scope, index, bind)) return false;
  CheckExplicitConnLegality(scope, bind);
  SynthesizeExplicitDefault(scope, bind);
  CheckPortModportConsistency(scope, binding, kConnExpr, bind.child_port);

  scope.inst.port_bindings.push_back(binding);
  return true;
}

ImplicitPortTarget Elaborator::TargetSeen(const PortBindScope& scope,
                                          std::string_view name,
                                          ImportsSeen imports) {
  using Kind = ImplicitPortTarget::Kind;
  const std::function<std::optional<Kind>(std::string_view, std::string_view)>
      kKindInPackage = [this](std::string_view package,
                              std::string_view object) -> std::optional<Kind> {
    const std::string_view kOrigin =
        ProvidedNameOrigin(unit_, pkg_provided_names_, package, object);
    if (kOrigin.empty()) return std::nullopt;
    const std::optional<Constness> kConstness =
        ConstnessAmong(FindPackage(unit_, kOrigin)->items, object, {});
    if (!kConstness) return Kind::kNone;
    return *kConstness == Constness::kWritable ? Kind::kSignal
                                               : Kind::kConstant;
  };
  const std::function<bool(std::size_t)> kWildcardCountsAt =
      [&](std::size_t depth) {
        return imports == ImportsSeen::kAll ||
               DepthClaimingFromAWildcard(*scope.parent_mod->decl, name,
                                          scope.item) == depth;
      };
  return FindImplicitPortTarget(
      name, {*scope.parent_mod, gen_prefix_scopes_, typedefs_,
             procedure_locals_[scope.item], kKindInPackage, kWildcardCountsAt,
             scope.inst.resolved->is_checker,
             imports != ImportsSeen::kClaimedByTheTarget});
}

ImplicitPortTarget Elaborator::TargetNamed(const PortBindScope& scope,
                                           std::string_view name,
                                           bool is_wildcard) {
  using Kind = ImplicitPortTarget::Kind;
  const ImportsSeen kOfAnInstance =
      is_wildcard ? ImportsSeen::kClaimed : ImportsSeen::kAll;
  const ImplicitPortTarget kTarget = TargetSeen(
      scope, name,
      scope.inst.is_bound ? ImportsSeen::kClaimedByTheTarget : kOfAnInstance);
  const auto& ports = scope.inst.resolved->ports;
  const auto kPort = std::ranges::find(ports, name, &RtlirPort::name);
  const bool kDriven =
      kPort != ports.end() && kPort->direction != Direction::kInput;
  return kDriven && kTarget.kind != Kind::kSignal ? ImplicitPortTarget{}
                                                  : kTarget;
}

void Elaborator::NameTarget(Expr* name, const ImplicitPortTarget& target) {
  if (NearestSupplier(target.block_depth, name->text) == target.block_depth)
    return;
  if (target.package.empty()) {
    name->enclosing_scope_depth = static_cast<int>(target.block_depth);
  } else {
    name->scope_prefix = ProvidedNameOrigin(unit_, pkg_provided_names_,
                                            target.package, name->text);
  }
  names_bound_outward_.push_back(name);
}

void Elaborator::BindWildcardDeclaredPort(const PortBindScope& scope,
                                          const RtlirPort& port,
                                          const ImplicitPortTarget& target,
                                          RtlirPortBinding& binding) {
  const ModuleItem* item = scope.item;
  RtlirModule* parent_mod = scope.parent_mod;

  const PortBindCtx kPortCtx{diag_,
                             item,
                             parent_mod,
                             nettype_net_names_,
                             var_types_,
                             net_names_,
                             interconnect_names_,
                             interface_inst_types_,
                             interfaces_below_};

  CheckImplicitConnectionTypes(kPortCtx, true, target, port);
  CheckDirectionalConnectionLegality(
      kPortCtx,
      IdentConnection{port.direction, port.name, port.name, port.is_var});
  auto* expr = arena_.Create<Expr>();
  expr->kind = ExprKind::kIdentifier;
  expr->text = port.name;
  expr->range.start = item->loc;
  NameTarget(expr, target);
  binding.connection = expr;
  if (binding.direction != Direction::kInput &&
      binding.direction != Direction::kRef) {
    RecordOutputPortVariable(port.name, item->loc);
  }
}

bool Elaborator::MeetsNoSignal(const PortBindScope& scope,
                               std::string_view name,
                               const ImplicitPortTarget& target) {
  const bool kInTheModuleAlone =
      gen_prefix_scopes_.empty() && !scope.item->inst_in_procedure;
  if (target.Found() && kInTheModuleAlone) return false;
  if (std::ranges::contains(procedure_locals_[scope.item], name)) return false;
  const std::optional<NameAhead> kNearest =
      NearestNameAhead(*scope.parent_mod->decl, name, scope.item);
  if (!kNearest) return false;
  return kNearest->in_a_procedure || !target.Found() ||
         kNearest->depth > target.block_depth;
}

void Elaborator::BindPortByItsName(const PortBindScope& scope,
                                   const RtlirPort& port,
                                   RtlirPortBinding& binding) {
  const ImplicitPortTarget kTarget = TargetNamed(scope, port.name, true);
  if (MeetsNoSignal(scope, port.name, kTarget)) {
    ReportWildcardMeetsNoSignal(scope, port, diag_);
  } else if (kTarget.Found()) {
    BindWildcardDeclaredPort(scope, port, kTarget, binding);
  } else if (port.default_value) {
    binding.connection = port.default_value;
    binding.takes_default = true;
    binding.unconnected = true;
  } else if (port.direction != Direction::kRef) {
    ReportWildcardFindsNothing(scope, port, diag_);
  }
}

void Elaborator::BindOneWildcardPort(const PortBindScope& scope,
                                     const RtlirPort& port) {
  RtlirModuleInst& inst = scope.inst;
  const ModuleItem* item = scope.item;

  RtlirPortBinding binding;
  binding.port_name = port.name;
  binding.port_index = IndexOfPort(inst, port);
  binding.direction = port.direction;
  binding.width = port.width;
  binding.port_expr = port.port_expr;

  if (port.is_interface_port) {
    if (port.interface_type_name.empty()) {
      diag_.Error(item->loc,
                  std::format("implicit .* port connection cannot reference "
                              "generic interface port '{}' of module '{}'",
                              port.name, inst.module_name),
                  Subclause("25.3.3"));
    } else if (!FindBlockInterface(port.name, gen_prefix_scopes_,
                                   interface_inst_types_, interfaces_below_)
                    .empty() ||
               TargetNamed(scope, port.name, true).Found()) {
      auto* expr = arena_.Create<Expr>();
      expr->kind = ExprKind::kIdentifier;
      expr->text = port.name;
      expr->range.start = item->loc;
      binding.connection = expr;
    }
  } else if (port.name.empty()) {
    ReportWildcardMeetsUnnamedPort(scope, port, diag_);
  } else {
    BindPortByItsName(scope, port, binding);
  }

  if (binding.connection) {
    inst.port_bindings.push_back(binding);
  }
}

void Elaborator::BindWildcardPorts(const PortBindScope& scope) {
  const auto& child_ports = scope.inst.resolved->ports;
  for (const auto& port : child_ports) {
    if (PortExplicitlyConnected(scope.item->inst_ports, port.name)) continue;
    BindOneWildcardPort(scope, port);
  }
}

void Elaborator::BindTrailingInputPorts(const PortBindScope& scope) {
  RtlirModuleInst& inst = scope.inst;
  const ModuleItem* item = scope.item;
  const auto& child_ports = inst.resolved->ports;

  size_t first_unconnected = scope.is_ordered ? item->inst_ports.size() : 0;
  for (size_t i = first_unconnected; i < child_ports.size(); ++i) {
    const auto& port = child_ports[i];
    if (port.direction != Direction::kInput) continue;

    if (!scope.is_ordered &&
        PortExplicitlyConnected(item->inst_ports, port.name)) {
      continue;
    }

    RtlirPortBinding binding;
    binding.port_name = port.name;
    binding.port_index = i;
    binding.direction = port.direction;
    binding.width = port.width;
    binding.port_expr = port.port_expr;
    binding.unconnected = true;

    if (port.default_value) {
      binding.connection = port.default_value;
      binding.takes_default = true;
    } else {
      binding.connection = DefaultInputConnection(
          arena_, port, scope.has_pull, scope.inst.resolved->unconnected_drive);
    }

    if (binding.connection) {
      inst.port_bindings.push_back(binding);
    }
  }
}

}  // namespace delta
