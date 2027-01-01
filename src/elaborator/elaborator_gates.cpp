#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <functional>
#include <numeric>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_gate_array_terminals.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_primitives.h"
#include "elaborator/rtlir_scopes.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_gate_type.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

struct NetScope {
  const RtlirModule* mod;
  const ScopedDeclarations& names;

  [[nodiscard]] std::string_view NameOf(const Expr* id) const {
    return DeclaredScopedName(id->text, names.scopes, names.declared);
  }
};

}  // namespace

static const RtlirVariable* FindVariableByName(std::string_view name,
                                               const RtlirModule* mod) {
  for (const auto& v : mod->variables) {
    if (v.name == name) return &v;
  }
  return nullptr;
}

static const Expr* SelectedName(const Expr* term) {
  while (term->kind == ExprKind::kSelect) term = term->base;
  return term;
}

struct SwitchNet {
  NetType net_type;
  std::string_view nettype;
  const std::vector<uint32_t>* bits_by_selects;
};

static std::optional<SwitchNet> SwitchNetNamed(std::string_view name,
                                               const RtlirModule& mod) {
  for (const RtlirNet& net : mod.nets) {
    if (net.name == name)
      return SwitchNet{net.net_type, net.nettype_name, &net.bits_by_selects};
  }
  for (const RtlirPort& port : mod.ports) {
    if (port.Declares(name) && !port.is_var)
      return SwitchNet{port.net_type, port.nettype_name, &port.bits_by_selects};
  }
  return std::nullopt;
}

static std::optional<SwitchNet> OwnNet(const Expr* term,
                                       const NetScope& where) {
  const Expr* id = SelectedName(term);
  if (id->kind != ExprKind::kIdentifier) return std::nullopt;
  return SwitchNetNamed(where.NameOf(id), *where.mod);
}

static const char* DisallowedControlVariableKind(const Expr* term,
                                                 const NetScope& where) {
  if (term->kind != ExprKind::kIdentifier) return nullptr;
  auto* var = FindVariableByName(where.NameOf(term), where.mod);
  if (!var) return nullptr;
  if (var->is_real) return "real";
  if (var->is_string) return "string";
  if (var->is_chandle) return "chandle";
  if (var->is_event) return "event";
  return nullptr;
}

static bool IsBidirectionalSwitch(GateKind kind) {
  GateType type = GateTypeOf(kind);
  return type == GateType::kPassSwitch || type == GateType::kPassEnSwitch;
}

static bool IsResistiveBidirectionalSwitch(GateKind kind) {
  return (kind == GateKind::kRtran || kind == GateKind::kRtranif0 ||
          kind == GateKind::kRtranif1);
}

static bool IsControlBidirectionalSwitch(GateKind kind) {
  return GateTypeOf(kind) == GateType::kPassEnSwitch;
}

static bool HasEachSwitchTerminal(const ModuleItem* item) {
  const size_t kTerminals =
      IsControlBidirectionalSwitch(item->gate_kind) ? 3 : 2;
  return item->gate_terminals.size() == kTerminals;
}

static void CheckBidirControlInputType(const ModuleItem* item,
                                       const NetScope& where,
                                       DiagEngine& diag) {
  const auto& terms = item->gate_terminals;
  if (auto* bad = DisallowedControlVariableKind(terms[2], where)) {
    diag.Error(item->loc,
               std::format("control input of pass-enable switch cannot be "
                           "of type '{}'; expected a 4-state net, 4-state "
                           "variable, or 2-state variable",
                           bad),
               Subclause("28.8"));
  }
}

static void ReportMixedNettypes(SourceLoc loc, DiagEngine& diag) {
  diag.Error(loc,
             "bidirectional pass switch cannot connect a user-defined "
             "nettype to a built-in net",
             Subclause("28.8"));
}

static void CheckBidirNettypeCompatibility(
    const ModuleItem* item, const NetScope& where, DiagEngine& diag,
    const std::unordered_map<std::string_view, std::string_view>&
        nettype_canonical) {
  const std::optional<SwitchNet> kFirst =
      OwnNet(item->gate_terminals[0], where);
  const std::optional<SwitchNet> kSecond =
      OwnNet(item->gate_terminals[1], where);
  if (!kFirst || !kSecond) return;
  if (kFirst->nettype.empty() != kSecond->nettype.empty()) {
    ReportMixedNettypes(item->loc, diag);
    return;
  }
  if (!NettypesMatch(kFirst->nettype, kSecond->nettype, nettype_canonical)) {
    diag.Error(item->loc,
               std::format("bidirectional pass switch cannot connect "
                           "different user-defined nettypes ('{}' and '{}')",
                           kFirst->nettype, kSecond->nettype),
               Subclause("28.8"));
  }
}

void ValidateBidirectionalSwitchConnections(
    const ModuleItem* item, const RtlirModule* mod,
    const ScopedDeclarations& names, DiagEngine& diag,
    const std::unordered_map<std::string_view, std::string_view>&
        nettype_canonical) {
  const GateKind kKind = item->gate_kind;
  if (!IsBidirectionalSwitch(kKind) || !HasEachSwitchTerminal(item)) return;
  const NetScope kWhere{mod, names};
  if (IsControlBidirectionalSwitch(kKind)) {
    CheckBidirControlInputType(item, kWhere, diag);
  }
  CheckBidirNettypeCompatibility(item, kWhere, diag, nettype_canonical);
}

struct FoundTerminal {
  std::optional<SwitchNet> net = std::nullopt;
  bool names_something = true;
  bool in_another_scope = false;
};

static std::optional<SwitchNet> NetSeenFrom(const TreeSite& site,
                                            std::string_view name) {
  for (auto scope = site.scopes.rbegin(); scope != site.scopes.rend();
       ++scope) {
    const std::string kScoped = std::string(*scope).append(name);
    if (std::optional<SwitchNet> net = SwitchNetNamed(kScoped, site.mod))
      return net;
    if (FindVariableByName(kScoped, &site.mod) != nullptr) return std::nullopt;
  }
  return SwitchNetNamed(name, site.mod);
}

static bool IsMemberOfOwnObject(const Expr* member, const TreeSite& site) {
  const Expr* root = member;
  while (root->kind == ExprKind::kMemberAccess) root = SelectedName(root->lhs);
  return NamesVariableOf(site.mod, site.scopes, root->text) ||
         SwitchNetNamed(root->text, site.mod).has_value();
}

static FoundTerminal FindInAnotherScope(const Expr* name,
                                        const SwitchPlace& at) {
  FoundTerminal found{.names_something = false, .in_another_scope = true};
  std::vector<ScopeStep> steps;
  if (!AppendScopeSteps(name, at.constants, steps)) return found;
  const std::span<const ScopeStep> kSteps(steps);
  for (size_t kept = steps.size(); kept > 1; --kept) {
    const std::optional<PatternTarget> kObject =
        ResolveSteps(kSteps.first(kept), at.site, at.unit_constants);
    if (!kObject) continue;
    found.names_something = true;
    if (kept == steps.size() && kObject->module != nullptr)
      found.net = SwitchNetNamed(kObject->declared_name, *kObject->module);
    break;
  }
  return found;
}

static FoundTerminal FindTerminal(const Expr* term, const SwitchPlace& at) {
  const Expr* name = SelectedName(term);
  if (name->kind == ExprKind::kIdentifier)
    return {.net = NetSeenFrom(at.site, name->text)};
  if (name->kind != ExprKind::kMemberAccess ||
      IsMemberOfOwnObject(name, at.site))
    return {};
  return FindInAnotherScope(name, at);
}

static bool HoldsOneBit(const Expr* term, const SwitchNet& net) {
  if (term->index_end != nullptr) return false;
  size_t selects = 0;
  for (const Expr* at = term; at->kind == ExprKind::kSelect; at = at->base)
    ++selects;
  const std::vector<uint32_t>& bits = *net.bits_by_selects;
  return selects >= bits.size() || bits[selects] == 1;
}

static void CheckResistiveTerminal(const Expr* term, const FoundTerminal& found,
                                   const ModuleItem& item, DiagEngine& diag) {
  if (found.net && !found.net->nettype.empty()) {
    diag.Error(item.loc,
               "resistive bidirectional pass switch terminal cannot "
               "connect to a user-defined net type",
               Subclause("28.8"));
    return;
  }
  const bool kEachTakesABit = item.inst_range_left != nullptr;
  if (!found.names_something ||
      (found.net && (kEachTakesABit || HoldsOneBit(term, *found.net))))
    return;
  diag.Error(item.loc,
             "a resistive bidirectional pass switch terminal connects to a "
             "single bit: a scalar net or one bit selected from a vector "
             "net",
             Subclause("28.8"));
}

static void CheckBidirTerminal(const Expr* term, const ModuleItem& item,
                               const SwitchPlace& at, DiagEngine& diag) {
  if (term->kind == ExprKind::kConcatenation &&
      item.inst_range_left != nullptr) {
    for (const Expr* part : term->elements)
      CheckBidirTerminal(part, item, at, diag);
    return;
  }
  const FoundTerminal kFound = FindTerminal(term, at);
  if (kFound.net && kFound.net->net_type == NetType::kUwire) {
    diag.Error(item.loc,
               "uwire net cannot connect to a bidirectional terminal of a "
               "bidirectional pass switch",
               Subclause("6.6.2"));
  }
  if (IsResistiveBidirectionalSwitch(item.gate_kind))
    CheckResistiveTerminal(term, kFound, item, diag);
}

void CheckSwitchTerminals(const ModuleItem& item, const SwitchPlace& at,
                          DiagEngine& diag) {
  const Expr* first = item.gate_terminals[0];
  const Expr* second = item.gate_terminals[1];
  CheckBidirTerminal(first, item, at, diag);
  CheckBidirTerminal(second, item, at, diag);
  const FoundTerminal kFirst = FindTerminal(first, at);
  const FoundTerminal kSecond = FindTerminal(second, at);
  if (!kFirst.in_another_scope && !kSecond.in_another_scope) return;
  if (kFirst.net && kSecond.net &&
      kFirst.net->nettype.empty() != kSecond.net->nettype.empty())
    ReportMixedNettypes(item.loc, diag);
}

static size_t DrivenTerminalCount(const ModuleItem* item) {
  const size_t kCount = item->gate_terminals.size();
  if (item->kind == ModuleItemKind::kUdpInst)
    return std::min<size_t>(kCount, 1);
  switch (GateTypeOf(item->gate_kind)) {
    case GateType::kNOutputGate:
      return kCount - 1;
    case GateType::kPassSwitch:
    case GateType::kPassEnSwitch:
      return std::min<size_t>(kCount, 2);
    default:
      return 1;
  }
}

std::vector<size_t> PrimitiveDrivenTerminalIndices(const ModuleItem* item) {
  std::vector<size_t> indices(DrivenTerminalCount(item));
  std::iota(indices.begin(), indices.end(), size_t{0});
  return indices;
}

static uint32_t StructuralNetExprWidth(const Expr* t, const NetScope& where,
                                       const ScopeMap& scope) {
  if (t->kind == ExprKind::kSelect) return SelectLhsWidth(t, scope);
  if (t->kind == ExprKind::kIdentifier)
    return LookupNameWidth(where.NameOf(t), where.mod);
  uint32_t total = 0;
  for (const Expr* e : t->elements) {
    const uint32_t kWidth = StructuralNetExprWidth(e, where, scope);
    if (kWidth == 0) return 0;
    total += kWidth;
  }
  return total;
}

void ValidatePrimitiveOutputTerminalWidths(const ModuleItem* item,
                                           const RtlirModule* mod,
                                           const ScopeMap& scope,
                                           const ScopedDeclarations& names,
                                           DiagEngine& diag) {
  const bool kIsUdp = item->kind == ModuleItemKind::kUdpInst;

  if (item->inst_range_left != nullptr) return;

  const auto& terms = item->gate_terminals;
  for (size_t i : PrimitiveDrivenTerminalIndices(item)) {
    auto* t = terms[i];
    if (!t) continue;
    uint32_t w = StructuralNetExprWidth(t, {mod, names}, scope);
    if (w == 0 || w == 1) continue;
    const char* terminal = kIsUdp ? "user-defined primitive output terminal"
                                  : "primitive output or inout terminal";
    diag.Error(item->loc,
               std::format("{} must be a 1-bit net or structural net "
                           "expression (got width {})",
                           terminal, w),
               Subclause("4.9.6"));
  }
}

static Expr* BuildBinaryChain(Arena& arena, TokenKind op,
                              const std::vector<Expr*>& inputs) {
  Expr* result = inputs[0];
  for (size_t i = 1; i < inputs.size(); ++i) {
    auto* bin = arena.Create<Expr>();
    bin->kind = ExprKind::kBinary;
    bin->op = op;
    bin->lhs = result;
    bin->rhs = inputs[i];
    result = bin;
  }
  return result;
}

static Expr* WrapInvert(Arena& arena, Expr* inner) {
  auto* inv = arena.Create<Expr>();
  inv->kind = ExprKind::kUnary;
  inv->op = TokenKind::kTilde;
  inv->lhs = inner;
  return inv;
}

static Expr* MakeIntLiteral(Arena& arena, uint64_t val) {
  auto* lit = arena.Create<Expr>();
  lit->kind = ExprKind::kIntegerLiteral;
  lit->int_val = val;
  return lit;
}

static Expr* MakeHighZ(Arena& arena) {
  auto* lit = arena.Create<Expr>();
  lit->kind = ExprKind::kUnbasedUnsizedLiteral;
  lit->text = "'z";
  return lit;
}

static Expr* MakeTernary(Arena& arena, Expr* cond, Expr* t, Expr* f) {
  auto* tern = arena.Create<Expr>();
  tern->kind = ExprKind::kTernary;
  tern->condition = cond;
  tern->true_expr = t;
  tern->false_expr = f;
  return tern;
}

static TokenKind NInputGateOperator(GateKind kind) {
  switch (kind) {
    case GateKind::kAnd:
    case GateKind::kNand:
      return TokenKind::kAmp;
    case GateKind::kOr:
    case GateKind::kNor:
      return TokenKind::kPipe;
    default:
      return TokenKind::kCaret;
  }
}

static Expr* BuildNInputGateExpr(Arena& arena, GateKind kind,
                                 const std::vector<Expr*>& terminals) {
  const std::vector<Expr*> kInputs(terminals.begin() + 1, terminals.end());
  const bool kInverts = kind == GateKind::kNand || kind == GateKind::kNor ||
                        kind == GateKind::kXnor;
  Expr* chain = BuildBinaryChain(arena, NInputGateOperator(kind), kInputs);
  if (kInverts) return WrapInvert(arena, chain);
  if (kInputs.size() > 1) return chain;
  return WrapInvert(arena, WrapInvert(arena, chain));
}

static void ApplyGateDelays(RtlirContAssign& ca, const ModuleItem* item) {
  ca.delay = item->gate_delay;
  ca.delay_fall = item->gate_delay_fall;
  ca.delay_decay = item->gate_delay_decay;
  ca.drive_strength0 = item->drive_strength0;
  ca.drive_strength1 = item->drive_strength1;
}

static void ElaborateBufNotGate(ModuleItem* item, RtlirModule* mod,
                                Arena& arena) {
  auto kind = item->gate_kind;
  auto& terms = item->gate_terminals;
  if (terms.size() < 2) return;
  auto* input = terms.back();
  for (size_t i = 0; i + 1 < terms.size(); ++i) {
    Expr* rhs = (kind == GateKind::kNot)
                    ? WrapInvert(arena, input)
                    : WrapInvert(arena, WrapInvert(arena, input));
    RtlirContAssign ca;
    ca.lhs = terms[i];
    ca.rhs = rhs;
    ca.width = LookupLhsWidth(ca.lhs, mod);
    ApplyGateDelays(ca, item);
    mod->assigns.push_back(ca);
  }
}

static void ElaborateBufifNotifGate(ModuleItem* item, RtlirModule* mod,
                                    Arena& arena) {
  auto kind = item->gate_kind;
  auto& terms = item->gate_terminals;
  if (terms.size() != 3) return;
  auto* data = terms[1];
  auto* ctrl = terms[2];
  bool invert = (kind == GateKind::kNotif0 || kind == GateKind::kNotif1);
  bool conduct_on_one =
      (kind == GateKind::kBufif1 || kind == GateKind::kNotif1);
  Expr* pass = invert ? WrapInvert(arena, data)
                      : WrapInvert(arena, WrapInvert(arena, data));
  Expr* hi_z = MakeHighZ(arena);
  Expr* rhs = conduct_on_one ? MakeTernary(arena, ctrl, pass, hi_z)
                             : MakeTernary(arena, ctrl, hi_z, pass);
  RtlirContAssign ca;
  ca.lhs = terms[0];
  ca.rhs = rhs;
  ca.width = LookupLhsWidth(ca.lhs, mod);
  ca.three_state_ctrl = ctrl;
  ca.three_state_pass = pass;
  ApplyGateDelays(ca, item);
  mod->assigns.push_back(ca);
}

struct MosSwitch {
  Expr* out;
  Expr* data;
  Expr* ctrl;
  bool conducts_on_one;
  bool resistive;
};

static void EmitMosSwitch(const MosSwitch& sw, const ModuleItem* item,
                          RtlirModule* mod, Arena& arena) {
  Expr* conducting =
      sw.conducts_on_one
          ? MakeTernary(arena, sw.ctrl, sw.data, MakeHighZ(arena))
          : MakeTernary(arena, sw.ctrl, MakeHighZ(arena), sw.data);
  auto* data_is_z = arena.Create<Expr>();
  data_is_z->kind = ExprKind::kBinary;
  data_is_z->op = TokenKind::kEqEqEq;
  data_is_z->lhs = sw.data;
  data_is_z->rhs = MakeHighZ(arena);
  RtlirContAssign ca;
  ca.lhs = sw.out;
  ca.rhs = MakeTernary(arena, data_is_z, MakeHighZ(arena), conducting);
  ca.width = LookupLhsWidth(ca.lhs, mod);
  ca.from_nonresistive_switch = !sw.resistive;
  ca.from_resistive_switch = sw.resistive;
  ca.data_input = sw.data;
  ca.three_state_ctrl = sw.ctrl;
  ca.three_state_pass = sw.data;
  ApplyGateDelays(ca, item);
  mod->assigns.push_back(ca);
}

static void ElaborateMosGate(ModuleItem* item, RtlirModule* mod, Arena& arena) {
  auto kind = item->gate_kind;
  auto& terms = item->gate_terminals;
  if (terms.size() != 3) return;
  EmitMosSwitch({terms[0], terms[1], terms[2],
                 kind == GateKind::kNmos || kind == GateKind::kRnmos,
                 kind == GateKind::kRnmos || kind == GateKind::kRpmos},
                item, mod, arena);
}

static void ElaboratePullGate(ModuleItem* item, RtlirModule* mod,
                              Arena& arena) {
  auto kind = item->gate_kind;
  auto& terms = item->gate_terminals;
  bool is_up = (kind == GateKind::kPullup);
  uint8_t driving = is_up ? item->drive_strength1 : item->drive_strength0;
  if (driving == 0) driving = 3;
  RtlirContAssign ca;
  ca.lhs = terms[0];
  ca.rhs = MakeIntLiteral(arena, is_up ? 1 : 0);
  ca.width = LookupLhsWidth(ca.lhs, mod);
  ca.drive_strength0 = is_up ? 0 : driving;
  ca.drive_strength1 = is_up ? driving : 0;
  mod->assigns.push_back(ca);
}

static void ElaborateCmosGate(ModuleItem* item, RtlirModule* mod,
                              Arena& arena) {
  auto& terms = item->gate_terminals;
  if (terms.size() != 4) return;
  bool resistive = item->gate_kind == GateKind::kRcmos;
  EmitMosSwitch({terms[0], terms[1], terms[2], true, resistive}, item, mod,
                arena);
  EmitMosSwitch({terms[0], terms[1], terms[3], false, resistive}, item, mod,
                arena);
}

static void ElaborateNInputGate(ModuleItem* item, RtlirModule* mod,
                                Arena& arena) {
  RtlirContAssign ca;
  ca.lhs = item->gate_terminals[0];
  ca.rhs = BuildNInputGateExpr(arena, item->gate_kind, item->gate_terminals);
  ca.width = LookupLhsWidth(ca.lhs, mod);
  ApplyGateDelays(ca, item);
  mod->assigns.push_back(ca);
}

static void ElaborateBidirSwitch(ModuleItem* item, RtlirModule* mod) {
  auto& terms = item->gate_terminals;
  if (!HasEachSwitchTerminal(item)) return;
  RtlirBidirSwitch sw;
  sw.kind = item->gate_kind;
  sw.terminal_a = terms[0];
  sw.terminal_b = terms[1];
  if (IsControlBidirectionalSwitch(item->gate_kind)) sw.control = terms[2];
  sw.turn_on_delay = item->gate_delay;
  sw.turn_off_delay = item->gate_delay_fall;
  mod->bidir_switches.push_back(sw);
}

static void ElaborateOneGate(ModuleItem* item, RtlirModule* mod, Arena& arena) {
  switch (GateTypeOf(item->gate_kind)) {
    case GateType::kNOutputGate:
      ElaborateBufNotGate(item, mod, arena);
      break;
    case GateType::kEnableGate:
      ElaborateBufifNotifGate(item, mod, arena);
      break;
    case GateType::kPassSwitch:
    case GateType::kPassEnSwitch:
      ElaborateBidirSwitch(item, mod);
      break;
    case GateType::kMosSwitch:
      ElaborateMosGate(item, mod, arena);
      break;
    case GateType::kPullGate:
      ElaboratePullGate(item, mod, arena);
      break;
    case GateType::kCmosSwitch:
      ElaborateCmosGate(item, mod, arena);
      break;
    default:
      ElaborateNInputGate(item, mod, arena);
      break;
  }
}

std::optional<uint32_t> InstanceArrayLength(const ModuleItem* item,
                                            const ScopeMap& scope) {
  if (item->inst_range_left == nullptr || item->inst_range_right == nullptr) {
    return std::nullopt;
  }
  auto lhi = ConstEvalInt(item->inst_range_left, scope);
  auto rhi = ConstEvalInt(item->inst_range_right, scope);
  if (!lhi || !rhi) return std::nullopt;
  return static_cast<uint32_t>(std::abs(*lhi - *rhi) + 1);
}

bool ExpandInstanceArray(
    ModuleItem* item, const RtlirModule* mod, Arena& arena,
    const ScopeMap& scope,
    const std::function<void(ModuleItem*)>& elaborate_element) {
  auto len = InstanceArrayLength(item, scope);
  if (!len) return false;
  uint32_t array_len = *len;
  if (array_len <= 1) return false;
  std::vector<Expr*> saved = item->gate_terminals;
  for (uint32_t p = 0; p < array_len; ++p) {
    item->gate_terminals =
        InstanceArrayElementTerminals(saved, {mod, scope, arena}, array_len, p);
    elaborate_element(item);
  }
  item->gate_terminals = std::move(saved);
  return true;
}

void ElaborateGateInst(ModuleItem* item, RtlirModule* mod, Arena& arena,
                       const ScopeMap& scope) {
  mod->gate_insts.push_back(item);
  if (IsBidirectionalSwitch(item->gate_kind) && HasEachSwitchTerminal(item))
    mod->switch_insts.push_back({.item = item});

  if (ExpandInstanceArray(item, mod, arena, scope,
                          [mod, &arena](ModuleItem* element) {
                            ElaborateOneGate(element, mod, arena);
                          }))
    return;

  ElaborateOneGate(item, mod, arena);
}

}  // namespace delta
