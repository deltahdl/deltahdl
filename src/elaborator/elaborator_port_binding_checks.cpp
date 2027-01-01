#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/interconnect_merges.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/sdf_annotate_calls.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

std::string_view NameInside(const RtlirPortBinding& binding) {
  const Expr* inside = binding.port_expr;
  const bool kIsAName =
      inside != nullptr && inside->kind == ExprKind::kIdentifier;
  return kIsAName ? inside->text : binding.port_name;
}

void Elaborator::CheckPortCoercion(const RtlirModuleInst& inst, SourceLoc loc) {
  std::unordered_set<std::string_view> child_assign_targets;
  for (const auto& ca : inst.resolved->assigns) {
    if (ca.lhs->kind == ExprKind::kIdentifier)
      child_assign_targets.insert(ca.lhs->text);
  }

  for (const auto& binding : inst.port_bindings) {
    if (binding.direction == Direction::kInput &&
        child_assign_targets.count(NameInside(binding))) {
      diag_.Warning(loc,
                    std::format("port '{}' is declared as input but is driven "
                                "inside module '{}'",
                                binding.port_name, inst.module_name),
                    Subclause("23.3.3.1"));
    }

    if (binding.direction == Direction::kOutput && binding.connection &&
        binding.connection->kind == ExprKind::kIdentifier &&
        cont_assign_targets_.count(DeclaredScopedName(
            binding.connection->text, gen_prefix_scopes_, declared_names_))) {
      diag_.Warning(
          loc,
          std::format("port '{}' is declared as output but its connection "
                      "'{}' is also driven externally",
                      binding.port_name, binding.connection->text),
          Subclause("23.3.3.1"));
    }
  }
}

void CoerceDrivenInputPorts(RtlirModuleInst& inst, const RtlirModule* parent) {
  std::unordered_set<std::string_view> driven;
  for (const auto& ca : inst.resolved->assigns) {
    if (ca.lhs->kind == ExprKind::kIdentifier) driven.insert(ca.lhs->text);
  }
  std::unordered_set<std::string_view> parent_nets;
  for (const auto& net : parent->nets) parent_nets.insert(net.name);
  for (auto& binding : inst.port_bindings) {
    if (binding.direction != Direction::kInput ||
        !driven.contains(NameInside(binding)) ||
        binding.connection == nullptr ||
        binding.connection->kind != ExprKind::kIdentifier ||
        !parent_nets.contains(binding.connection->text)) {
      continue;
    }
    const auto& ports = inst.resolved->ports;
    auto port = std::find_if(ports.begin(), ports.end(), [&](const auto& p) {
      return p.name == binding.port_name;
    });
    if (port->is_var) continue;
    binding.direction = Direction::kInout;
  }
}

static const RtlirPort& ChildPortNamed(
    const std::vector<RtlirPort>& child_ports, std::string_view name) {
  return *std::ranges::find(child_ports, name, &RtlirPort::name);
}

static const RtlirPort* FindBoundChildPort(
    const std::vector<RtlirPort>& child_ports,
    const RtlirPortBinding& binding) {
  if (!binding.connection) return nullptr;
  return &ChildPortNamed(child_ports, binding.port_name);
}

static bool PortLeftUnconnected(const std::vector<RtlirPort>& child_ports,
                                const ModuleItem* item,
                                std::string_view port_name) {
  bool is_ordered =
      !item->inst_ports.empty() && item->inst_ports[0].first.empty();
  if (is_ordered) {
    const auto kIndex = static_cast<size_t>(
        &ChildPortNamed(child_ports, port_name) - child_ports.data());
    return kIndex >= item->inst_ports.size();
  }
  for (const auto& [kPname, kConn] : item->inst_ports) {
    (void)kConn;
    if (kPname == port_name) return false;
  }
  return true;
}

void Elaborator::CheckUwirePortMerge(RtlirModuleInst& inst,
                                     const ModuleItem* item,
                                     RtlirModule* parent_mod) {
  const auto& child_ports = inst.resolved->ports;

  for (auto& binding : inst.port_bindings) {
    const RtlirPort* port_it = FindBoundChildPort(child_ports, binding);
    if (!port_it) continue;
    if (PortLeftUnconnected(child_ports, item, binding.port_name)) continue;

    NetType internal_net = port_it->declared_net_type;
    bool internal_is_uwire = (internal_net == NetType::kUwire);

    bool external_is_net = false;
    bool external_is_uwire = false;
    if (binding.connection->kind == ExprKind::kIdentifier) {
      NetType ext = FindSignalNetType(binding.connection->text, parent_mod);
      external_is_net = (ext != NetType::kNone);
      external_is_uwire = (ext == NetType::kUwire);
    }

    if (!internal_is_uwire && !external_is_uwire) continue;

    binding.uwire_net_join =
        (internal_net != NetType::kNone) && external_is_net;
    if (!binding.uwire_net_join) {
      WarnUwireNotMerged(diag_, item->loc, binding.port_name, inst.inst_name);
    }
  }
}

void Elaborator::CheckInterconnectPortMerge(const RtlirModuleInst& inst,
                                            const ModuleItem* item,
                                            RtlirModule* mod) {
  const auto& child_ports = inst.resolved->ports;

  for (const auto& binding : inst.port_bindings) {
    const RtlirPort* port_it = FindBoundChildPort(child_ports, binding);
    if (!port_it) continue;

    const Expr* conn = binding.connection;
    const InterconnectMerges::Net kOuter{mod, conn->text};
    const InterconnectMerges::Net kInner{inst.resolved, binding.port_name};
    const bool kOuterIsInterconnect =
        conn->kind == ExprKind::kIdentifier &&
        interconnect_names_.count(conn->text) != 0;
    if (port_it->is_interconnect && kOuterIsInterconnect) {
      interconnect_merges_.Join(kOuter, kInner, item->loc, binding.port_name,
                                inst.inst_name);
    } else if (port_it->is_interconnect) {
      interconnect_merges_.MarkTyped(kInner,
                                     FindSignalNetType(conn->text, mod));
    } else if (kOuterIsInterconnect) {
      interconnect_merges_.MarkTyped(kOuter, port_it->net_type);
    }
  }
}

void Elaborator::ResolveInterconnectPrimitiveTerminals(
    const std::vector<Expr*>& terminals, RtlirModule* mod) {
  for (const auto* term : terminals) {
    if (!term || term->kind != ExprKind::kIdentifier) continue;
    if (interconnect_names_.count(term->text) == 0) continue;
    interconnect_merges_.MarkTyped({mod, term->text}, NetType::kNone);
    auto scoped = ScopedName(term->text);
    for (auto& net : mod->nets) {
      if (net.name == scoped && net.net_type == NetType::kInterconnect) {
        net.net_type = NetType::kWire;
        break;
      }
    }
    interconnect_names_.erase(term->text);
  }
}

struct ConnectedShape {
  uint32_t num_dims = 0;
  std::vector<uint32_t> sizes;
};

static void CheckUnpackedArrayPortBinding(
    DiagEngine& diag, const ModuleItem* item, const RtlirPortBinding& binding,
    const RtlirPort& port, const std::optional<ConnectedShape>& conn) {
  if (!conn) {
    diag.Error(item->loc,
               std::format("unpacked array port '{}' requires a matching "
                           "unpacked array connection",
                           binding.port_name),
               Subclause("23.3.3.5"));
    return;
  }

  if (conn->num_dims != port.num_unpacked_dims) {
    diag.Error(
        item->loc,
        std::format("unpacked array port '{}' has {} unpacked dimension(s) "
                    "but connection has {}",
                    binding.port_name, port.num_unpacked_dims, conn->num_dims),
        Subclause("23.3.3.5"));
    return;
  }

  for (uint32_t d = 0; d < port.num_unpacked_dims; ++d) {
    if (d < port.unpacked_dim_sizes.size() && d < conn->sizes.size() &&
        conn->sizes[d] != 0 && port.unpacked_dim_sizes[d] != conn->sizes[d]) {
      diag.Error(
          item->loc,
          std::format("unpacked array port '{}' dimension {} has size {} "
                      "but connection has size {}",
                      binding.port_name, d, port.unpacked_dim_sizes[d],
                      conn->sizes[d]),
          Subclause("23.3.3.5"));
      break;
    }
  }
}

using ArrayInfoMap =
    std::unordered_map<std::string_view, Elaborator::VarArrayInfo>;
static const Elaborator::VarArrayInfo* ConnectedArrayInfo(
    const Expr* connection, const ArrayInfoMap& vars,
    const ArrayInfoMap& nets) {
  if (connection->kind != ExprKind::kIdentifier) return nullptr;
  if (auto it = vars.find(connection->text); it != vars.end()) {
    return &it->second;
  }
  auto it = nets.find(connection->text);
  return it != nets.end() ? &it->second : nullptr;
}

static uint32_t SliceWidth(const Expr* sel, const ScopeMap& scope) {
  if (sel->is_part_select_plus || sel->is_part_select_minus) {
    auto width = ConstEvalInt(sel->index_end, scope);
    return width && *width > 0 ? static_cast<uint32_t>(*width) : 0;
  }
  auto left = ConstEvalInt(sel->index, scope);
  auto right = ConstEvalInt(sel->index_end, scope);
  if (!left || !right) return 0;
  return static_cast<uint32_t>(std::abs(*left - *right) + 1);
}

static std::optional<ConnectedShape> ConnectedArrayShape(
    const Expr* connection, const ArrayInfoMap& vars, const ArrayInfoMap& nets,
    const ScopeMap& scope) {
  std::vector<const Expr*> selects;
  const Expr* base = connection;
  while (base->kind == ExprKind::kSelect) {
    selects.push_back(base);
    base = base->base;
  }
  const Elaborator::VarArrayInfo* info = ConnectedArrayInfo(base, vars, nets);
  if (info == nullptr) return std::nullopt;
  ConnectedShape shape{info->num_unpacked_dims, info->dim_sizes};
  shape.sizes.resize(shape.num_dims, 0);
  uint32_t dim = 0;
  for (auto it = selects.rbegin(); it != selects.rend(); ++it) {
    if (dim >= shape.num_dims) return std::nullopt;
    if ((*it)->index_end == nullptr) {
      shape.sizes.erase(shape.sizes.begin() + dim);
      --shape.num_dims;
      continue;
    }
    shape.sizes[dim++] = SliceWidth(*it, scope);
  }
  return shape;
}

static std::optional<ConnectedShape> InterfacePortArrayShape(
    std::string_view name, const RtlirModule& parent_mod) {
  for (const RtlirPort& port : parent_mod.ports) {
    if (port.name == name && port.is_interface_port &&
        port.num_unpacked_dims != 0) {
      return ConnectedShape{.num_dims = port.num_unpacked_dims,
                            .sizes = port.unpacked_dim_sizes};
    }
  }
  return std::nullopt;
}

static std::optional<ConnectedShape> InterfaceArrayShape(
    const Expr* connection, const RtlirModule& parent) {
  if (connection->kind != ExprKind::kIdentifier) return std::nullopt;
  for (const RtlirModuleInst& child : parent.children) {
    if (child.array.path == connection->text) {
      const std::vector<InstArrayDim>& dims = child.array.dims;
      ConnectedShape shape{.num_dims = static_cast<uint32_t>(dims.size()),
                           .sizes = {}};
      shape.sizes.reserve(dims.size());
      for (const InstArrayDim& dim : dims)
        shape.sizes.push_back(static_cast<uint32_t>(dim.Size()));
      return shape;
    }
    if (child.inst_name == connection->text && child.item != nullptr &&
        !child.item->inst_dims.empty()) {
      return ConnectedShape{
          .num_dims = static_cast<uint32_t>(child.item->inst_dims.size()),
          .sizes = {}};
    }
  }
  return InterfacePortArrayShape(connection->text, parent);
}

static bool IsASignalOfItsModule(const RtlirPort& port) {
  return port.has_data_type && !port.is_interface_port && !port.is_interconnect;
}

static std::optional<SignalSigning> FindSignalSigning(std::string_view name,
                                                      const RtlirModule* mod) {
  for (const auto& var : mod->variables) {
    if (var.name == name)
      return SignalSigning{var.is_signed, var.is_4state, var.is_real};
  }
  for (const auto& net : mod->nets) {
    if (net.name == name)
      return SignalSigning{net.is_signed, net.is_4state,
                           IsRealType(net.data_kind)};
  }
  for (const RtlirPort& port : mod->ports) {
    if (port.Declares(name) && IsASignalOfItsModule(port))
      return SignalSigning{port.is_signed, port.is_4state,
                           IsRealType(port.data_kind)};
  }
  return std::nullopt;
}

ConnectedSignalType TypeOfSignal(std::string_view name,
                                 const RtlirModule& mod) {
  return {.width = FindSignalWidth(name, &mod),
          .signing = FindSignalSigning(name, &mod)};
}

static bool WidthsDiffer(const RtlirPort& port,
                         const ConnectedSignalType& signal) {
  return port.has_data_type && signal.width != 0 && signal.width != port.width;
}

static bool SigningOrStatesDiffer(const RtlirPort& port,
                                  const ConnectedSignalType& signal) {
  if (!port.has_data_type || !signal.signing) return false;
  return signal.signing->is_signed != port.is_signed ||
         signal.signing->is_4state != port.is_4state;
}

static bool OneAloneIsReal(const RtlirPort& port,
                           const ConnectedSignalType& signal) {
  return port.has_data_type && signal.signing &&
         signal.signing->is_real != IsRealType(port.data_kind);
}

bool PortAndSignalDiffer(const RtlirPort& port, std::string_view name,
                         const RtlirModule* parent) {
  const ConnectedSignalType kSignal = TypeOfSignal(name, *parent);
  return WidthsDiffer(port, kSignal) || OneAloneIsReal(port, kSignal) ||
         SigningOrStatesDiffer(port, kSignal);
}

void ReportNonEquivalentImplicitConnection(DiagEngine& diag, SourceLoc loc,
                                           bool is_wildcard,
                                           const RtlirPort& port,
                                           const ConnectedSignalType& signal) {
  std::string_view form = is_wildcard ? ".*" : "named";
  std::string_view rule = is_wildcard ? "23.3.2.4" : "23.3.2.3";
  if (WidthsDiffer(port, signal)) {
    diag.Error(loc,
               std::format("implicit {} port connection '.{}' requires "
                           "equivalent data types (port width {}, signal "
                           "width {})",
                           form, port.name, port.width, signal.width),
               Subclause(rule));
    return;
  }
  if (OneAloneIsReal(port, signal)) {
    diag.Error(loc,
               std::format("implicit {} port connection '.{}' requires "
                           "equivalent data types (one of the port and the "
                           "signal is real and the other is not)",
                           form, port.name),
               Subclause(rule));
    return;
  }
  if (!SigningOrStatesDiffer(port, signal)) return;
  diag.Error(loc,
             std::format("implicit {} port connection '.{}' requires "
                         "equivalent data types (the port and the signal "
                         "differ in signing or in their number of states)",
                         form, port.name),
             Subclause(rule));
}

static bool PackageDeclaresSignal(const CompilationUnit* unit,
                                  std::string_view pkg_name,
                                  std::string_view name) {
  auto declares = [name](const ModuleItem* item) {
    return (item->kind == ModuleItemKind::kVarDecl ||
            item->kind == ModuleItemKind::kNetDecl) &&
           item->name == name;
  };
  return std::ranges::any_of(unit->packages, [&](const PackageDecl* pkg) {
    return pkg->name == pkg_name && std::ranges::any_of(pkg->items, declares);
  });
}

bool ImportBringsInSignal(const RtlirModule* mod, const CompilationUnit* unit,
                          std::string_view name) {
  return std::ranges::any_of(mod->imports, [&](const RtlirImport& imp) {
    return (imp.is_wildcard || imp.item_name == name) &&
           imp.scope_prefix.empty() &&
           PackageDeclaresSignal(unit, imp.package_name, name);
  });
}

static bool ConnectsAnArrayPort(const RtlirPort& port,
                                const RtlirPortBinding& binding) {
  return port.num_unpacked_dims != 0 && binding.connection != nullptr &&
         !binding.unconnected &&
         binding.connection->kind != ExprKind::kAssignmentPattern;
}

void Elaborator::ValidateUnpackedArrayPorts(const RtlirModuleInst& inst,
                                            const ModuleItem* item,
                                            RtlirModule* parent_mod) {
  const auto& child_ports = inst.resolved->ports;
  ScopeMap scope = BuildParamScope(parent_mod);

  for (const auto& binding : inst.port_bindings) {
    const RtlirPort& port = ChildPortNamed(child_ports, binding.port_name);
    if (port.is_interface_port || !ConnectsAnArrayPort(port, binding)) continue;
    CheckUnpackedArrayPortBinding(
        diag_, item, binding, port,
        ConnectedArrayShape(binding.connection, var_array_info_,
                            net_array_info_, scope));
  }
}

void ReportInterfaceArraysOfAnotherShape(const RtlirModuleInst& inst,
                                         const RtlirModule& parent,
                                         DiagEngine& diag) {
  if (inst.port_bindings.empty() || !inst.item->inst_dims.empty()) return;
  for (const RtlirPortBinding& binding : inst.port_bindings) {
    const RtlirPort& port =
        ChildPortNamed(inst.resolved->ports, binding.port_name);
    if (!port.is_interface_port || !ConnectsAnArrayPort(port, binding))
      continue;
    CheckUnpackedArrayPortBinding(
        diag, inst.item, binding, port,
        InterfaceArrayShape(binding.connection, parent));
  }
}

static void CheckInstanceArrayUnpackedConn(
    const PortBindCtx& ctx, const RtlirPortBinding& binding,
    const RtlirPort& port, const Elaborator::VarArrayInfo& conn,
    const std::vector<uint32_t>& inst_dim_sizes) {
  uint32_t expected_dims =
      static_cast<uint32_t>(inst_dim_sizes.size()) + port.num_unpacked_dims;
  if (conn.num_unpacked_dims != expected_dims) {
    ctx.diag.Error(
        ctx.item->loc,
        std::format("unpacked array connection to port '{}' has {} "
                    "dimension(s) but expected {}",
                    binding.port_name, conn.num_unpacked_dims, expected_dims),
        Subclause("23.3.3.5"));
    return;
  }
  for (size_t d = 0; d < inst_dim_sizes.size(); ++d) {
    if (d < conn.dim_sizes.size() && conn.dim_sizes[d] != inst_dim_sizes[d]) {
      ctx.diag.Error(ctx.item->loc,
                     std::format("unpacked array connection to port '{}' "
                                 "dimension {} has size {} but instance array "
                                 "has size {}",
                                 binding.port_name, d, conn.dim_sizes[d],
                                 inst_dim_sizes[d]),
                     Subclause("23.3.3.5"));
      return;
    }
  }
  for (uint32_t d = 0; d < port.num_unpacked_dims; ++d) {
    uint32_t ci = static_cast<uint32_t>(inst_dim_sizes.size()) + d;
    if (ci < conn.dim_sizes.size() && d < port.unpacked_dim_sizes.size() &&
        conn.dim_sizes[ci] != port.unpacked_dim_sizes[d]) {
      ctx.diag.Error(ctx.item->loc,
                     std::format("unpacked array connection to port '{}' "
                                 "port dimension {} has size {} but port "
                                 "expects {}",
                                 binding.port_name, d, conn.dim_sizes[ci],
                                 port.unpacked_dim_sizes[d]),
                     Subclause("23.3.3.5"));
      return;
    }
  }
}

namespace {

struct InstArrayConnEnv {
  const RtlirModule* parent_mod;
  const std::vector<uint32_t>& inst_dim_sizes;
  uint32_t total_instances;
  const std::unordered_map<std::string_view, Elaborator::VarArrayInfo>&
      var_array_info;
};

void CheckOneInstanceArrayBinding(const PortBindCtx& ctx,
                                  const RtlirPortBinding& binding,
                                  const RtlirPort& port,
                                  const InstArrayConnEnv& env) {
  if (binding.connection->kind != ExprKind::kIdentifier) return;
  auto it = env.var_array_info.find(binding.connection->text);
  if (it != env.var_array_info.end()) {
    CheckInstanceArrayUnpackedConn(ctx, binding, port, it->second,
                                   env.inst_dim_sizes);
    return;
  }
  const uint32_t kConnWidth =
      FindSignalWidth(binding.connection->text, env.parent_mod);
  if (kConnWidth == 0 || kConnWidth == port.width) return;
  const uint32_t kExpectedWidth = port.width * env.total_instances;
  if (kConnWidth == kExpectedWidth) return;
  ctx.diag.Error(
      ctx.item->loc,
      std::format("packed array connection to port '{}' has width {} "
                  "but expected {} ({} instances * port width {})",
                  binding.port_name, kConnWidth, kExpectedWidth,
                  env.total_instances, port.width),
      Subclause("23.3.3.5"));
}

}  // namespace

void Elaborator::ValidateInstanceArrayPorts(
    const RtlirModuleInst& inst, const ModuleItem* item,
    RtlirModule* parent_mod, const std::vector<uint32_t>& inst_dim_sizes,
    uint32_t total_instances) {
  const auto& child_ports = inst.resolved->ports;
  const PortBindCtx kPortCtx{diag_,
                             item,
                             parent_mod,
                             nettype_net_names_,
                             var_types_,
                             net_names_,
                             interconnect_names_,
                             interface_inst_types_,
                             interfaces_below_};
  const InstArrayConnEnv kEnv{parent_mod, inst_dim_sizes, total_instances,
                              var_array_info_};

  for (const auto& binding : inst.port_bindings) {
    const RtlirPort* port_it = FindBoundChildPort(child_ports, binding);
    if (!port_it) continue;
    CheckOneInstanceArrayBinding(kPortCtx, binding, *port_it, kEnv);
  }
}

void ReportVariableOnInout(const PortBindCtx& ctx, std::string_view name,
                           std::string_view port_name, bool port_is_var) {
  if (ctx.var_types.count(name) == 0 || ctx.net_names.count(name) != 0) return;
  ctx.diag.Error(ctx.item->loc,
                 std::format("variable '{}' cannot be connected to inout port "
                             "'{}'",
                             name, port_name),
                 port_is_var ? Subclause("23.3.3.2") : Subclause("23.3.3.3"));
}

void CheckInoutConnectionParts(const PortBindCtx& ctx, const Expr* conn_expr,
                               const RtlirPort& port,
                               std::string_view port_name) {
  if (port.direction != Direction::kInout) return;
  if (conn_expr->kind == ExprKind::kConcatenation) {
    for (const Expr* part : conn_expr->elements)
      CheckInoutConnectionParts(ctx, part, port, port_name);
    return;
  }
  const Expr* object = conn_expr;
  while (object->kind == ExprKind::kSelect) object = object->base;
  ReportVariableOnInout(ctx, object->text, port_name, port.is_var);
}

}  // namespace delta
