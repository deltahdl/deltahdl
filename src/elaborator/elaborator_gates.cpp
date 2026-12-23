#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <functional>
#include <numeric>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_gate_array_terminals.h"
#include "elaborator/elaborator_helpers.h"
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

static const RtlirNet* FindNet(const Expr* id, const NetScope& where) {
  const std::string_view kName = where.NameOf(id);
  for (const auto& n : where.mod->nets) {
    if (n.name == kName) return &n;
  }
  return nullptr;
}

static const RtlirNet* TerminalNet(const Expr* term, const NetScope& where) {
  const Expr* id = SelectedName(term);
  return id->kind == ExprKind::kIdentifier ? FindNet(id, where) : nullptr;
}

static bool NamesAnotherScope(const Expr* term, const NetScope& where) {
  const Expr* root = SelectedName(term);
  if (root->kind != ExprKind::kMemberAccess) return false;
  while (root->kind == ExprKind::kMemberAccess) root = SelectedName(root->lhs);
  return FindNet(root, where) == nullptr;
}

static bool MayBeScalarNetOrBitSelect(const Expr* term, const NetScope& where) {
  if (term->index_end != nullptr) return false;
  if (NamesAnotherScope(term, where)) return true;
  const RtlirNet* net = TerminalNet(term, where);
  return net != nullptr && (term->kind == ExprKind::kSelect || net->width == 1);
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

static void CheckBidirUwireTerminals(const ModuleItem* item,
                                     const NetScope& where, DiagEngine& diag) {
  const auto& terms = item->gate_terminals;
  for (size_t i = 0; i < 2; ++i) {
    auto* net = TerminalNet(terms[i], where);
    if (net && net->net_type == NetType::kUwire) {
      diag.Error(item->loc,
                 "uwire net cannot connect to a bidirectional terminal of a "
                 "bidirectional pass switch",
                 Subclause("6.6.2"));
    }
  }
}

static void CheckResistiveBidirTerminals(const ModuleItem* item,
                                         const NetScope& where,
                                         DiagEngine& diag) {
  const auto& terms = item->gate_terminals;
  for (size_t i = 0; i < 2; ++i) {
    auto* net = TerminalNet(terms[i], where);
    if (net && net->is_user_nettype) {
      diag.Error(item->loc,
                 "resistive bidirectional pass switch terminal cannot "
                 "connect to a user-defined net type",
                 Subclause("28.8"));
      continue;
    }
    if (!MayBeScalarNetOrBitSelect(terms[i], where)) {
      diag.Error(item->loc,
                 "a resistive bidirectional pass switch terminal connects to a "
                 "single bit: a scalar net or one bit selected from a vector "
                 "net",
                 Subclause("28.8"));
    }
  }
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

static void CheckBidirNettypeCompatibility(
    const ModuleItem* item, const NetScope& where, DiagEngine& diag,
    const std::unordered_map<std::string_view, std::string_view>&
        nettype_canonical) {
  const auto& terms = item->gate_terminals;
  auto* n0 = TerminalNet(terms[0], where);
  auto* n1 = TerminalNet(terms[1], where);
  if (!n0 || !n1) return;
  if (n0->is_user_nettype != n1->is_user_nettype) {
    diag.Error(item->loc,
               "bidirectional pass switch cannot connect a user-defined "
               "nettype to a built-in net",
               Subclause("28.8"));
    return;
  }
  if (n0->is_user_nettype &&
      !NettypesMatch(n0->nettype_name, n1->nettype_name, nettype_canonical)) {
    diag.Error(item->loc,
               std::format("bidirectional pass switch cannot connect "
                           "different user-defined nettypes ('{}' and '{}')",
                           n0->nettype_name, n1->nettype_name),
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

  CheckBidirUwireTerminals(item, kWhere, diag);

  if (IsResistiveBidirectionalSwitch(kKind)) {
    CheckResistiveBidirTerminals(item, kWhere, diag);
  }

  if (IsControlBidirectionalSwitch(kKind)) {
    CheckBidirControlInputType(item, kWhere, diag);
  }

  CheckBidirNettypeCompatibility(item, kWhere, diag, nettype_canonical);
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

  if (ExpandInstanceArray(item, mod, arena, scope,
                          [mod, &arena](ModuleItem* element) {
                            ElaborateOneGate(element, mod, arena);
                          }))
    return;

  ElaborateOneGate(item, mod, arena);
}

}  // namespace delta
