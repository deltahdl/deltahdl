#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/packed_range.h"
#include "common/source_loc.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_specify_internal.h"
#include "elaborator/expression_spelling.h"
#include "elaborator/rtlir.h"
#include "elaborator/specify_constants.h"
#include "elaborator/specify_parameter_uses.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/ast_type.h"

namespace delta {

void RegisterSpecifyBlockSpecparams(const ModuleItem* item, RtlirModule* mod,
                                    SpecparamNameSets names, DiagEngine& diag) {
  std::unordered_set<std::string_view> in_block;
  for (const auto* sp : item->specify_items) {
    if (sp->kind != SpecifyItemKind::kSpecparam || sp->is_pathpulse) continue;
    if (!in_block.insert(sp->param_name).second) {
      diag.Error(sp->loc,
                 std::format("redeclaration of specparam '{}' in the specify "
                             "block",
                             sp->param_name),
                 Subclause("3.13"));
    }
    names.specparams.insert(sp->param_name);
    names.constants.insert(sp->param_name);
    RtlirVariable var;
    var.name = sp->param_name;
    var.loc = sp->loc;
    SetSpecparamStorage(var, *mod);
    mod->variables.push_back(var);
  }
}

namespace {

using IfaceMap = std::unordered_map<std::string_view, const ModuleDecl*>;

struct IfaceTerminal {
  bool names_signal = false;
  Direction dir = Direction::kNone;
};

struct TerminalRole {
  Direction allowed_dir;
  std::string_view role;
  std::string_view dir_phrase;
  bool require_net;
};

TerminalRole SourceRole() {
  return {Direction::kInput, "source", "input or inout", true};
}
TerminalRole DestRole() {
  return {Direction::kOutput, "destination", "output or inout", false};
}

struct ModuleSignals {
  SignalSet local;
  SignalSet variable_ports;
  SignalSet local_nets;
};

struct SignalScope {
  const PortMap& port_map;
  const ModuleSignals& signals;
  const IfaceMap& iface_map;
};

bool ItemGivesSignal(const ModuleItem& item, std::string_view name) {
  if (item.kind == ModuleItemKind::kNetDecl ||
      item.kind == ModuleItemKind::kVarDecl) {
    return item.name == name;
  }
  std::vector<const Expr*> implicit_nets;
  CollectBareIdents(item.assign_lhs, implicit_nets);
  for (const auto& [kPort, kConn] : item.inst_ports) {
    CollectBareIdents(kConn, implicit_nets);
  }
  return std::ranges::any_of(implicit_nets,
                             [name](const Expr* e) { return e->text == name; });
}

bool DeclaresSignal(const ModuleDecl& iface, std::string_view name) {
  for (const auto* ports : {&iface.ports, &iface.port_expr_objects}) {
    if (std::ranges::any_of(
            *ports, [name](const PortDecl& p) { return p.name == name; })) {
      return true;
    }
  }
  return std::ranges::any_of(iface.items, [name](const ModuleItem* item) {
    return ItemGivesSignal(*item, name);
  });
}

IfaceTerminal SignalOfModport(const ModuleDecl& iface, std::string_view modport,
                              std::string_view name) {
  for (const auto* mp : iface.modports) {
    if (mp->name != modport) continue;
    for (const auto& member : mp->ports) {
      if (member.name != name) continue;
      return {.names_signal = member.direction != Direction::kNone,
              .dir = member.direction};
    }
  }
  return {.names_signal = false, .dir = Direction::kNone};
}

IfaceTerminal ResolveIfaceTerminal(const SpecifyTerminal& t,
                                   const PortMap& port_map,
                                   const IfaceMap& iface_map) {
  auto pit = port_map.find(t.interface_name);
  if (pit == port_map.end() || pit->second->direction != Direction::kNone) {
    return {.names_signal = false, .dir = Direction::kNone};
  }
  const DataType& type = pit->second->data_type;
  auto iit = iface_map.find(type.type_name);
  if (iit == iface_map.end()) {
    return {.names_signal = true, .dir = Direction::kNone};
  }
  if (!type.modport_name.empty()) {
    return SignalOfModport(*iit->second, type.modport_name, t.name);
  }
  return {.names_signal = DeclaresSignal(*iit->second, t.name),
          .dir = Direction::kNone};
}

void CheckIfacePathTerminal(const IfaceTerminal& ift, const SpecifyTerminal& t,
                            SourceLoc loc, const TerminalRole& tr,
                            DiagEngine& diag) {
  if (!ift.names_signal) {
    diag.Error(loc,
               std::format("module path {} '{}.{}' is not a signal of an "
                           "interface port of the module",
                           tr.role, t.interface_name, t.name),
               Subclause("25.6"));
    return;
  }
  if (ift.dir == Direction::kRef) {
    diag.Error(loc,
               std::format("ref modport member '{}.{}' cannot be used as "
                           "a terminal in a specify block",
                           t.interface_name, t.name),
               Subclause("25.6"));
    return;
  }
  if (ift.dir == Direction::kInput && tr.allowed_dir == Direction::kOutput) {
    diag.Error(loc,
               std::format("interface signal '{}.{}' is restricted by its "
                           "modport to an input and cannot be a module "
                           "path destination",
                           t.interface_name, t.name),
               Subclause("25.6"));
  } else if (ift.dir == Direction::kOutput &&
             tr.allowed_dir == Direction::kInput) {
    diag.Error(loc,
               std::format("interface signal '{}.{}' is restricted by its "
                           "modport to an output and cannot be a module "
                           "path source",
                           t.interface_name, t.name),
               Subclause("25.6"));
  }
}

bool CheckPathTerminalPort(const PortDecl* p, const SpecifyTerminal& t,
                           SourceLoc loc, const TerminalRole& tr,
                           DiagEngine& diag) {
  if (p->direction == Direction::kRef) {
    diag.Error(loc,
               std::format("ref port '{}' cannot be used as a "
                           "terminal in a specify block",
                           t.name),
               Subclause("25.6"));
    return true;
  }
  if (p->direction != tr.allowed_dir && p->direction != Direction::kInout) {
    diag.Error(loc,
               std::format("module path {} '{}' must be "
                           "connected to an {} port",
                           tr.role, t.name, tr.dir_phrase),
               Subclause("30.4.1"));
    return true;
  }
  return false;
}

bool PortIsVariable(const PortDecl& p, const ModuleSignals& signals) {
  if (p.data_type.kind == DataTypeKind::kImplicit && !p.has_explicit_var) {
    return signals.variable_ports.contains(p.name);
  }
  return !p.data_type.is_net;
}

void CheckSpecifyPathTerminal(const SpecifyTerminal& t, SourceLoc loc,
                              const SignalScope& scope, const TerminalRole& tr,
                              DiagEngine& diag) {
  if (!t.interface_name.empty()) {
    CheckIfacePathTerminal(
        ResolveIfaceTerminal(t, scope.port_map, scope.iface_map), t, loc, tr,
        diag);
    return;
  }
  auto it = scope.port_map.find(t.name);
  if (it != scope.port_map.end()) {
    if (CheckPathTerminalPort(it->second, t, loc, tr, diag)) return;
    if (tr.require_net && PortIsVariable(*it->second, scope.signals)) {
      diag.Error(loc,
                 std::format("module path source '{}' must be a net", t.name),
                 Subclause("30.4.1"));
    }
    return;
  }
  diag.Error(loc,
             std::format("module path {} '{}' is not connected "
                         "to an {} port",
                         tr.role, t.name, tr.dir_phrase),
             Subclause("30.4.1"));
}

PortMap BuildPortMap(const ModuleDecl* mod) {
  PortMap port_map;
  for (const auto& p : mod->ports) {
    if (!p.name.empty()) port_map[p.name] = &p;
  }
  for (const auto& p : mod->port_expr_objects) port_map[p.name] = &p;
  return port_map;
}

ModuleSignals BuildLocalSignals(const ModuleDecl* mod,
                                const PortMap& port_map) {
  ModuleSignals signals;
  for (auto* mi : mod->items) {
    if (mi->kind != ModuleItemKind::kNetDecl &&
        mi->kind != ModuleItemKind::kVarDecl) {
      continue;
    }
    if (!port_map.contains(mi->name)) {
      signals.local.insert(mi->name);
      if (mi->kind == ModuleItemKind::kNetDecl) {
        signals.local_nets.insert(mi->name);
      }
    } else if (mi->kind == ModuleItemKind::kVarDecl) {
      signals.variable_ports.insert(mi->name);
    }
  }
  return signals;
}

void CheckTimingTerminal(const SpecifyTerminal& t, SourceLoc loc,
                         const SignalScope& scope, DiagEngine& diag) {
  const PortMap& port_map = scope.port_map;
  const IfaceMap& iface_map = scope.iface_map;
  if (!t.interface_name.empty()) {
    IfaceTerminal ift = ResolveIfaceTerminal(t, port_map, iface_map);
    if (ift.dir == Direction::kRef) {
      diag.Error(loc,
                 std::format("ref modport member '{}.{}' cannot be used "
                             "as a terminal in a specify block",
                             t.interface_name, t.name),
                 Subclause("25.6"));
    }
    return;
  }
  auto it = port_map.find(t.name);
  if (it != port_map.end() && it->second->direction == Direction::kRef) {
    diag.Error(loc,
               std::format("ref port '{}' cannot be used as a "
                           "terminal in a specify block",
                           t.name),
               Subclause("25.6"));
  }
  if (it == port_map.end() && scope.signals.local.contains(t.name)) {
    diag.Error(loc,
               std::format("timing check terminal '{}' is not a port of the "
                           "module",
                           t.name),
               Subclause("31.2"));
  }
}

void CheckTimingCheckNotifier(const SpecifyItem* si, const SignalScope& scope,
                              DiagEngine& diag) {
  std::string_view n = si->timing_check.notifier;
  if (n.empty()) return;
  auto it = scope.port_map.find(n);
  bool is_net = it != scope.port_map.end()
                    ? !PortIsVariable(*it->second, scope.signals)
                    : scope.signals.local_nets.contains(n);
  if (!is_net) return;
  diag.Error(
      si->loc,
      std::format("timing check notifier '{}' is a net, not a variable", n),
      Subclause("31.6"));
}

void CheckPathDeclTerminals(const SpecifyItem* si, const PortMap& port_map,
                            const ModuleSignals& signals,
                            const IfaceMap& iface_map, DiagEngine& diag) {
  SignalScope scope{port_map, signals, iface_map};
  for (const auto& t : si->path.src_ports) {
    CheckSpecifyPathTerminal(t, si->loc, scope, SourceRole(), diag);
  }
  for (const auto& t : si->path.dst_ports) {
    CheckSpecifyPathTerminal(t, si->loc, scope, DestRole(), diag);
  }
}

void CheckSpecifyItemTerminals(const SpecifyItem* si, const PortMap& port_map,
                               const ModuleSignals& signals,
                               const IfaceMap& iface_map, DiagEngine& diag) {
  if (si->kind == SpecifyItemKind::kPathDecl) {
    CheckPathDeclTerminals(si, port_map, signals, iface_map, diag);
  } else if (si->kind == SpecifyItemKind::kTimingCheck) {
    SignalScope scope{port_map, signals, iface_map};
    CheckTimingTerminal(si->timing_check.ref_terminal, si->loc, scope, diag);
    CheckTimingTerminal(si->timing_check.data_terminal, si->loc, scope, diag);
    CheckTimingCheckNotifier(si, scope, diag);
  }
}

void ValidatePathTerminals(const ModuleDecl* mod, const PortMap& port_map,
                           const ModuleSignals& signals,
                           const IfaceMap& iface_map, DiagEngine& diag) {
  for (auto* item : mod->items) {
    if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
    for (auto* si : item->specify_items) {
      CheckSpecifyItemTerminals(si, port_map, signals, iface_map, diag);
    }
  }
}

struct BitSpan {
  int64_t low = 0;
  int64_t high = 0;
};

std::optional<BitSpan> SelectedSpan(const SpecifyTerminal& t,
                                    const SpecifyConstants& constants) {
  const Expr* last = t.range_right != nullptr ? t.range_right : t.range_left;
  const std::optional<int64_t> kFirst = constants.Value(t.range_left);
  const std::optional<int64_t> kSecond = constants.Value(last);
  if (!kFirst || !kSecond) return std::nullopt;
  const PartSelectIndices kEnds = PartSelectTargetIndices(
      *kFirst, *kSecond, t.range_kind == SpecifyRangeKind::kPlusIndexed,
      t.range_kind == SpecifyRangeKind::kMinusIndexed);
  return BitSpan{.low = std::min(kEnds.first, kEnds.second),
                 .high = std::max(kEnds.first, kEnds.second)};
}

bool ShareABit(const SpecifyTerminal& a, const SpecifyTerminal& b,
               const SpecifyConstants& constants) {
  if (a.name != b.name || a.interface_name != b.interface_name) return false;
  if (a.range_kind == SpecifyRangeKind::kNone ||
      b.range_kind == SpecifyRangeKind::kNone) {
    return true;
  }
  const std::optional<BitSpan> kSpanA = SelectedSpan(a, constants);
  const std::optional<BitSpan> kSpanB = SelectedSpan(b, constants);
  if (!kSpanA || !kSpanB) {
    return SameExpression(a.range_left, b.range_left);
  }
  return std::max(kSpanA->low, kSpanB->low) <=
         std::min(kSpanA->high, kSpanB->high);
}

int RefCategory(const SpecifyTerminal& t) {
  switch (t.range_kind) {
    case SpecifyRangeKind::kNone:
      return 0;
    case SpecifyRangeKind::kBitSelect:
      return 1;
    default:
      return 2;
  }
}

struct SharedPorts {
  bool any = false;
  bool same_form = true;
};

SharedPorts CompareTerminals(const std::vector<SpecifyTerminal>& a,
                             const std::vector<SpecifyTerminal>& b,
                             const SpecifyConstants& constants) {
  SharedPorts shared;
  for (const SpecifyTerminal& x : a) {
    for (const SpecifyTerminal& y : b) {
      if (!ShareABit(x, y, constants)) continue;
      shared.any = true;
      if (RefCategory(x) != RefCategory(y)) shared.same_form = false;
    }
  }
  return shared;
}

SharedPorts ComparePaths(const SpecifyPathDecl& a, const SpecifyPathDecl& b,
                         const SpecifyConstants& constants) {
  const SharedPorts kSources =
      CompareTerminals(a.src_ports, b.src_ports, constants);
  const SharedPorts kDestinations =
      CompareTerminals(a.dst_ports, b.dst_ports, constants);
  return {.any = kSources.any && kDestinations.any,
          .same_form = kSources.same_form && kDestinations.same_form};
}

std::vector<SpecifyItem*> ModuleSpecifyItems(const ModuleDecl* mod) {
  std::vector<SpecifyItem*> items;
  for (auto* item : mod->items) {
    if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
    items.insert(items.end(), item->specify_items.begin(),
                 item->specify_items.end());
  }
  return items;
}

bool IsSimplePath(const SpecifyPathDecl& path) {
  return path.edge == SpecifyEdge::kNone && path.data_source == nullptr;
}

void CheckIfnonePath(SpecifyItem* ifn,
                     const std::vector<SpecifyItem*>& unconditionals,
                     const SpecifyConstants& constants, DiagEngine& diag) {
  for (auto* un : unconditionals) {
    if (ComparePaths(ifn->path, un->path, constants).any) {
      diag.Error(ifn->loc,
                 "ifnone path conflicts with an unconditional "
                 "path on the same endpoints",
                 Subclause("30.4.4.4"));
      return;
    }
  }
}

void ValidateIfnonePaths(const ModuleDecl* mod,
                         const SpecifyConstants& constants, DiagEngine& diag) {
  std::vector<SpecifyItem*> ifnones;
  std::vector<SpecifyItem*> unconditionals;
  for (auto* si : ModuleSpecifyItems(mod)) {
    if (si->kind != SpecifyItemKind::kPathDecl) continue;
    if (si->path.is_ifnone) {
      ifnones.push_back(si);
    } else if (si->path.condition == nullptr && IsSimplePath(si->path)) {
      unconditionals.push_back(si);
    }
  }
  for (auto* ifn : ifnones) {
    CheckIfnonePath(ifn, unconditionals, constants, diag);
  }
}

std::vector<SpecifyItem*> CollectEdgePaths(const ModuleDecl* mod) {
  std::vector<SpecifyItem*> edge_paths;
  for (auto* si : ModuleSpecifyItems(mod)) {
    if (si->kind != SpecifyItemKind::kPathDecl) continue;
    if (si->path.edge == SpecifyEdge::kNone) continue;
    edge_paths.push_back(si);
  }
  return edge_paths;
}

void CheckEdgePathConsistency(const std::vector<SpecifyItem*>& edge_paths,
                              size_t cur, const SpecifyConstants& constants,
                              DiagEngine& diag) {
  for (size_t i = 0; i < cur; ++i) {
    const SharedPorts kShared =
        ComparePaths(edge_paths[i]->path, edge_paths[cur]->path, constants);
    if (kShared.any && !kShared.same_form) {
      diag.Error(edge_paths[cur]->loc,
                 "edge-sensitive paths to the same module path must "
                 "reference each port the same way (entire port, "
                 "bit-select, or part-select)",
                 Subclause("30.4.4.3"));
      break;
    }
  }
}

void ValidateEdgePathConsistency(const ModuleDecl* mod,
                                 const SpecifyConstants& constants,
                                 DiagEngine& diag) {
  std::vector<SpecifyItem*> edge_paths = CollectEdgePaths(mod);
  for (size_t j = 0; j < edge_paths.size(); ++j) {
    CheckEdgePathConsistency(edge_paths, j, constants, diag);
  }
}

void CheckEdgePathUniqueness(const std::vector<SpecifyItem*>& edge_paths,
                             size_t cur, const SpecifyConstants& constants,
                             DiagEngine& diag) {
  const SpecifyPathDecl& c = edge_paths[cur]->path;
  if (c.condition == nullptr) return;
  for (size_t i = 0; i < cur; ++i) {
    const SpecifyPathDecl& p = edge_paths[i]->path;
    if (p.condition == nullptr) continue;
    if (p.edge != c.edge) continue;
    if (!ComparePaths(p, c, constants).any) continue;
    if (!SameExpression(p.condition, c.condition)) {
      continue;
    }
    diag.Error(edge_paths[cur]->loc,
               "edge-sensitive state-dependent paths to the same module path "
               "must be made unique by edge, condition, or both",
               Subclause("30.4.4.3"));
    break;
  }
}

void ValidateEdgePathUniqueness(const ModuleDecl* mod,
                                const SpecifyConstants& constants,
                                DiagEngine& diag) {
  std::vector<SpecifyItem*> edge_paths = CollectEdgePaths(mod);
  for (size_t j = 0; j < edge_paths.size(); ++j) {
    CheckEdgePathUniqueness(edge_paths, j, constants, diag);
  }
}

int64_t SelectedWidth(const SpecifyTerminal& t,
                      const SpecifyConstants& constants) {
  if (t.range_kind == SpecifyRangeKind::kBitSelect) return 1;
  if (t.range_kind == SpecifyRangeKind::kPartSelect) {
    const std::optional<BitSpan> kSpan = SelectedSpan(t, constants);
    return kSpan ? kSpan->high - kSpan->low + 1 : 0;
  }
  return std::max<int64_t>(constants.Value(t.range_right).value_or(0), 0);
}

uint32_t TerminalWidth(const SpecifyTerminal& t, const PortMap& port_map,
                       const SpecifyConstants& constants) {
  if (t.range_kind != SpecifyRangeKind::kNone) {
    return static_cast<uint32_t>(SelectedWidth(t, constants));
  }
  if (!t.interface_name.empty()) return 0;
  auto it = port_map.find(t.name);
  if (it == port_map.end()) return 0;
  return EvalTypeWidth(it->second->data_type);
}

uint32_t SumWidths(const std::vector<SpecifyTerminal>& ts,
                   const PortMap& port_map, const SpecifyConstants& constants,
                   bool& known) {
  uint32_t total = 0;
  for (const auto& t : ts) {
    uint32_t w = TerminalWidth(t, port_map, constants);
    if (w == 0) {
      known = false;
      return uint32_t{0};
    }
    total += w;
  }
  return total;
}

void CheckEdgeParallelPathDestination(const SpecifyItem* si,
                                      const PortMap& port_map,
                                      const SpecifyConstants& constants,
                                      DiagEngine& diag) {
  for (const auto& t : si->path.dst_ports) {
    std::string_view form;
    if (t.range_kind == SpecifyRangeKind::kNone) {
      if (TerminalWidth(t, port_map, constants) > 1) form = "a vector";
    } else if (t.range_kind != SpecifyRangeKind::kBitSelect) {
      form = "a part-select";
    }
    if (form.empty()) continue;
    diag.Error(si->loc,
               std::format("destination '{}' of an edge-sensitive parallel "
                           "path is {}, where a scalar port or a bit-select "
                           "is required",
                           t.name, form),
               Subclause("30.4.3"));
  }
}

void CheckParallelPathWidth(const SpecifyItem* si, const PortMap& port_map,
                            const SpecifyConstants& constants,
                            DiagEngine& diag) {
  if (si->kind != SpecifyItemKind::kPathDecl) return;
  if (si->path.path_kind != SpecifyPathKind::kParallel) return;
  if (!IsSimplePath(si->path)) {
    CheckEdgeParallelPathDestination(si, port_map, constants, diag);
    return;
  }
  bool src_known = true;
  bool dst_known = true;
  uint32_t src_bits =
      SumWidths(si->path.src_ports, port_map, constants, src_known);
  uint32_t dst_bits =
      SumWidths(si->path.dst_ports, port_map, constants, dst_known);
  if (src_known && dst_known && src_bits != dst_bits) {
    diag.Error(si->loc,
               "parallel path source and destination must have "
               "equal bit widths",
               Subclause("30.4.5"));
  }
}

void ValidateParallelPathWidths(const ModuleDecl* mod, const PortMap& port_map,
                                const SpecifyConstants& constants,
                                DiagEngine& diag) {
  for (auto* item : mod->items) {
    if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
    for (auto* si : item->specify_items) {
      CheckParallelPathWidth(si, port_map, constants, diag);
    }
  }
}

void ReportPulseStyleConflicts(const SpecifyItem* si, const char* kw,
                               const SignalSet& path_dsts, DiagEngine& diag,
                               Subclause subclause) {
  for (const auto& out : si->path_outputs) {
    std::string_view sig = out.name;
    if (path_dsts.contains(sig)) {
      diag.Error(si->loc,
                 std::format("{} declaration for '{}' conflicts "
                             "with a module path that drives the "
                             "same output",
                             kw, sig),
                 subclause);
    }
  }
}

void CheckPulseStyleItem(const SpecifyItem* si, SignalSet& path_dsts,
                         DiagEngine& diag) {
  if (si->kind == SpecifyItemKind::kPathDecl) {
    for (const auto& t : si->path.dst_ports) path_dsts.insert(t.name);
    return;
  }
  if (si->kind == SpecifyItemKind::kPulsestyle) {
    ReportPulseStyleConflicts(si, "pulsestyle", path_dsts, diag,
                              Subclause("30.7.4.1"));
    return;
  }
  if (si->kind == SpecifyItemKind::kShowcancelled) {
    const char* kw =
        si->is_noshowcancelled ? "noshowcancelled" : "showcancelled";
    ReportPulseStyleConflicts(si, kw, path_dsts, diag, Subclause("30.7.4.2"));
  }
}

void ValidatePulseStyleConflicts(const ModuleDecl* mod, DiagEngine& diag) {
  SignalSet path_dsts;
  for (auto* si : ModuleSpecifyItems(mod)) {
    CheckPulseStyleItem(si, path_dsts, diag);
  }
}

void CheckItemDelayOperands(const SpecifyItem* si, const SignalSet& specparams,
                            DiagEngine& diag) {
  if (si->kind != SpecifyItemKind::kPathDecl) return;
  for (auto* d : si->path.delays) {
    CheckDelayExpr(d, si->loc, specparams, diag,
                   {"module path delay operand", Subclause("30.5")});
  }
}

void ValidateDelayOperands(const ModuleDecl* mod, DiagEngine& diag) {
  for (auto* item : mod->items) {
    if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
    SignalSet specparams = CollectSpecparamsInScope(mod, item);
    for (auto* si : item->specify_items) {
      CheckItemDelayOperands(si, specparams, diag);
    }
  }
}

void ValidateOneSpecifyModule(const ModuleDecl* mod, const IfaceMap& iface_map,
                              const SpecifyConstants& constants,
                              DiagEngine& diag) {
  PortMap port_map = BuildPortMap(mod);
  ModuleSignals signals = BuildLocalSignals(mod, port_map);

  ValidatePathTerminals(mod, port_map, signals, iface_map, diag);
  ValidateIfnonePaths(mod, constants, diag);
  ValidateEdgePathConsistency(mod, constants, diag);
  ValidateEdgePathUniqueness(mod, constants, diag);
  ValidateParallelPathWidths(mod, port_map, constants, diag);
  ValidatePulseStyleConflicts(mod, diag);
  ValidateDelayOperands(mod, diag);
  ValidateTimingCheckLimitOperands(mod, diag);
  ValidateTimingCheckFlags(mod, diag);
  ValidateNonNegativeLimits(mod, constants, diag);
  ValidateConditionExprs(mod, port_map, diag);
  ValidatePulseControlTerminals(mod, port_map, diag);
}

}  // namespace

void CheckDelayExpr(const Expr* e, SourceLoc loc, const SignalSet& specparams,
                    DiagEngine& diag, SpecifyConstantExpr constant_expr) {
  if (!e) return;
  switch (e->kind) {
    case ExprKind::kIdentifier:
      if (!specparams.contains(e->text)) {
        diag.Error(loc,
                   std::format("{} '{}' is not a specparam",
                               constant_expr.operand, e->text),
                   constant_expr.subclause);
      }
      return;
    case ExprKind::kUnary:
    case ExprKind::kPostfixUnary:
      CheckDelayExpr(e->lhs, loc, specparams, diag, constant_expr);
      return;
    case ExprKind::kBinary:
      CheckDelayExpr(e->lhs, loc, specparams, diag, constant_expr);
      CheckDelayExpr(e->rhs, loc, specparams, diag, constant_expr);
      return;
    case ExprKind::kTernary:
      CheckDelayExpr(e->condition, loc, specparams, diag, constant_expr);
      CheckDelayExpr(e->true_expr, loc, specparams, diag, constant_expr);
      CheckDelayExpr(e->false_expr, loc, specparams, diag, constant_expr);
      return;
    case ExprKind::kMinTypMax:
      CheckDelayExpr(e->lhs, loc, specparams, diag, constant_expr);
      CheckDelayExpr(e->condition, loc, specparams, diag, constant_expr);
      CheckDelayExpr(e->rhs, loc, specparams, diag, constant_expr);
      return;
    case ExprKind::kSelect:
      CheckDelayExpr(e->base, loc, specparams, diag, constant_expr);
      CheckDelayExpr(e->index, loc, specparams, diag, constant_expr);
      CheckDelayExpr(e->index_end, loc, specparams, diag, constant_expr);
      return;
    case ExprKind::kConcatenation:
    case ExprKind::kAssignmentPattern:
      for (auto* el : e->elements)
        CheckDelayExpr(el, loc, specparams, diag, constant_expr);
      return;
    case ExprKind::kReplicate:
      CheckDelayExpr(e->repeat_count, loc, specparams, diag, constant_expr);
      for (auto* el : e->elements)
        CheckDelayExpr(el, loc, specparams, diag, constant_expr);
      return;
    default:
      return;
  }
}

SignalSet CollectSpecparams(const ModuleItem* item) {
  SignalSet specparams;
  for (auto* si : item->specify_items) {
    if (si->kind == SpecifyItemKind::kSpecparam) {
      specparams.insert(si->param_name);
    }
  }
  return specparams;
}

SignalSet CollectSpecparamsInScope(const ModuleDecl* mod,
                                   const ModuleItem* block) {
  SignalSet specparams = CollectSpecparams(block);
  for (auto* item : mod->items) {
    if (item->kind == ModuleItemKind::kSpecparam) {
      specparams.insert(item->name);
    }
  }
  return specparams;
}

void Elaborator::ValidateSpecifyBlocks() {
  IfaceMap iface_map;
  for (const auto* iface : unit_->interfaces) iface_map[iface->name] = iface;
  auto check_modules = [&](const std::vector<ModuleDecl*>& modules) {
    for (auto* mod : modules) {
      const SpecifyConstants kConstants(*mod, typedefs_, arena_);
      ValidateOneSpecifyModule(mod, iface_map, kConstants, diag_);
    }
  };
  check_modules(unit_->modules);
  check_modules(unit_->interfaces);
  check_modules(unit_->programs);
  ReportParametersUsedInSpecifyBlocks(*unit_, diag_);
}

}  // namespace delta
