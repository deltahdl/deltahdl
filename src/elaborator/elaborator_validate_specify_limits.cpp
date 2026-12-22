#include <algorithm>
#include <format>
#include <initializer_list>
#include <iterator>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_validate_specify_internal.h"
#include "elaborator/specify_constants.h"
#include "elaborator/type_eval.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/ast_type.h"

namespace delta {

static ScopeMap BuildSpecifyConstantScope(const ModuleDecl* mod,
                                          const ModuleItem* block) {
  ScopeMap scope;
  for (const auto& param : mod->params) scope.emplace(param.first, 0);
  for (auto* item : mod->items) {
    if (item->kind == ModuleItemKind::kParamDecl) scope.emplace(item->name, 0);
  }
  for (std::string_view sp : CollectSpecparamsInScope(mod, block)) {
    scope.emplace(sp, 0);
  }
  return scope;
}

static bool IsConstantFlag(const Expr* flag, const ScopeMap& scope) {
  if (flag->kind != ExprKind::kMinTypMax) return IsConstantExpr(flag, scope);
  for (const Expr* member : {flag->lhs, flag->condition, flag->rhs}) {
    if (!IsConstantExpr(member, scope)) return false;
  }
  return true;
}

struct FlaggedTimingCheck {
  const SpecifyItem* si;
  std::string_view task;
  Subclause subclause;
};

static void CheckTimingCheckFlag(const Expr* flag, std::string_view name,
                                 const FlaggedTimingCheck& check,
                                 const ScopeMap& scope, DiagEngine& diag) {
  if (flag == nullptr || IsConstantFlag(flag, scope)) return;
  diag.Error(
      check.si->loc,
      std::format("{} {} is not a constant expression", check.task, name),
      check.subclause);
}

void ValidateTimingCheckFlags(const ModuleDecl* mod, DiagEngine& diag) {
  for (auto* item : mod->items) {
    if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
    ScopeMap scope = BuildSpecifyConstantScope(mod, item);
    for (auto* si : item->specify_items) {
      if (si->kind != SpecifyItemKind::kTimingCheck) continue;
      const auto& tc = si->timing_check;
      FlaggedTimingCheck check{si, "$timeskew", Subclause("31.4.2")};
      if (tc.check_kind == TimingCheckKind::kFullskew) {
        check = {si, "$fullskew", Subclause("31.4.3")};
      } else if (tc.check_kind != TimingCheckKind::kTimeskew) {
        continue;
      }
      CheckTimingCheckFlag(tc.event_based_flag, "event_based_flag", check,
                           scope, diag);
      CheckTimingCheckFlag(tc.remain_active_flag, "remain_active_flag", check,
                           scope, diag);
    }
  }
}

void ValidateTimingCheckLimitOperands(const ModuleDecl* mod, DiagEngine& diag) {
  for (auto* item : mod->items) {
    if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
    SignalSet specparams = CollectSpecparamsInScope(mod, item);
    for (auto* si : item->specify_items) {
      if (si->kind != SpecifyItemKind::kTimingCheck) continue;
      for (auto* lim : si->timing_check.limits) {
        CheckDelayExpr(lim, si->loc, specparams, diag,
                       {"timing check limit operand", Subclause("31.2")});
      }
    }
  }
}

struct NonNegativeLimit {
  TimingCheckKind kind;
  std::string_view task;
  Subclause subclause;
};

static constexpr NonNegativeLimit kNonNegativeLimits[] = {
    {.kind = TimingCheckKind::kSetup,
     .task = "$setup",
     .subclause = Subclause("31.3.1")},
    {.kind = TimingCheckKind::kHold,
     .task = "$hold",
     .subclause = Subclause("31.3.2")},
    {.kind = TimingCheckKind::kRemoval,
     .task = "$removal",
     .subclause = Subclause("31.3.4")},
    {.kind = TimingCheckKind::kRecovery,
     .task = "$recovery",
     .subclause = Subclause("31.3.5")},
    {.kind = TimingCheckKind::kSkew,
     .task = "$skew",
     .subclause = Subclause("31.4.1")},
    {.kind = TimingCheckKind::kTimeskew,
     .task = "$timeskew",
     .subclause = Subclause("31.4.2")},
    {.kind = TimingCheckKind::kFullskew,
     .task = "$fullskew",
     .subclause = Subclause("31.4.3")},
    {.kind = TimingCheckKind::kWidth,
     .task = "$width",
     .subclause = Subclause("31.4.4")},
    {.kind = TimingCheckKind::kPeriod,
     .task = "$period",
     .subclause = Subclause("31.4.5")},
};

static void ReportNegativeLimits(const SpecifyItem* si,
                                 const SpecifyConstants& constants,
                                 DiagEngine& diag) {
  const auto* check = std::ranges::find(
      kNonNegativeLimits, si->timing_check.check_kind, &NonNegativeLimit::kind);
  if (check == std::end(kNonNegativeLimits)) return;
  for (const Expr* limit : si->timing_check.limits) {
    if (!constants.IsNegative(limit)) continue;
    diag.Error(si->loc,
               std::format("{} timing check limit must be a non-negative "
                           "constant expression",
                           check->task),
               check->subclause);
  }
}

void ValidateNonNegativeLimits(const ModuleDecl* mod,
                               const SpecifyConstants& constants,
                               DiagEngine& diag) {
  for (const auto* item : mod->items) {
    for (const auto* si : item->specify_items) {
      if (si->kind != SpecifyItemKind::kTimingCheck) continue;
      ReportNegativeLimits(si, constants, diag);
    }
  }
}

bool IsAllowedConditionOp(TokenKind op) {
  switch (op) {
    case TokenKind::kTilde:
    case TokenKind::kAmp:
    case TokenKind::kPipe:
    case TokenKind::kCaret:
    case TokenKind::kCaretTilde:
    case TokenKind::kTildeCaret:
    case TokenKind::kTildeAmp:
    case TokenKind::kTildePipe:
    case TokenKind::kEqEq:
    case TokenKind::kBangEq:
    case TokenKind::kAmpAmp:
    case TokenKind::kPipePipe:
    case TokenKind::kBang:
      return true;
    default:
      return false;
  }
}

static std::string ConditionOpMessage(const Expr* e) {
  std::string_view form = e->kind == ExprKind::kPostfixUnary ? "postfix"
                          : e->kind == ExprKind::kUnary      ? "unary"
                                                             : "binary";
  return std::format(
      "{} operator {} is not permitted in a state-dependent path "
      "conditional expression",
      form, TokenKindName(e->op));
}

static std::string DottedName(const Expr* e) {
  if (e->kind == ExprKind::kSelect) return DottedName(e->base);
  if (e->kind != ExprKind::kMemberAccess) return std::string(e->text);
  return DottedName(e->lhs) + "." + DottedName(e->rhs);
}

static const Expr* HeadOfName(const Expr* e) {
  while (e->kind == ExprKind::kMemberAccess || e->kind == ExprKind::kSelect) {
    e = e->kind == ExprKind::kSelect ? e->base : e->lhs;
  }
  return e;
}

static void CheckConditionMemberOperand(const Expr* e, SourceLoc loc,
                                        const PortMap& port_map,
                                        DiagEngine& diag) {
  if (e->is_scope_resolution) return;
  if (port_map.contains(HeadOfName(e)->text)) return;
  diag.Error(loc,
             std::format("state-dependent path condition operand '{}' may "
                         "not be a hierarchical name reaching another scope",
                         DottedName(e)),
             Subclause("30.4.4.1"));
}

static void CheckConditionNameOperand(const Expr* e, SourceLoc loc,
                                      const PortMap& port_map,
                                      DiagEngine& diag) {
  auto it = port_map.find(e->text);
  if (it == port_map.end() || it->second->direction != Direction::kOutput) {
    return;
  }
  diag.Error(loc,
             std::format("state-dependent path condition operand "
                         "'{}' may not be an output port",
                         e->text),
             Subclause("30.4.4.1"));
}

static std::string_view ForbiddenConditionForm(ExprKind kind) {
  switch (kind) {
    case ExprKind::kInside:
      return "an inside expression";
    case ExprKind::kCast:
      return "a cast";
    case ExprKind::kStreamingConcat:
      return "a streaming concatenation";
    case ExprKind::kAssignmentPattern:
      return "an assignment pattern";
    case ExprKind::kTagged:
      return "a tagged expression";
    default:
      return {};
  }
}

void CheckConditionExpr(const Expr* e, SourceLoc loc, const PortMap& port_map,
                        DiagEngine& diag) {
  if (!e) return;
  if (std::string_view form = ForbiddenConditionForm(e->kind); !form.empty()) {
    diag.Error(loc,
               std::format("{} is not permitted in a state-dependent path "
                           "conditional expression",
                           form),
               Subclause("30.4.4.1"));
    return;
  }
  switch (e->kind) {
    case ExprKind::kIdentifier:
      CheckConditionNameOperand(e, loc, port_map, diag);
      return;
    case ExprKind::kMemberAccess:
      CheckConditionMemberOperand(e, loc, port_map, diag);
      return;
    case ExprKind::kUnary:
    case ExprKind::kPostfixUnary:
      if (!IsAllowedConditionOp(e->op)) {
        diag.Error(loc, ConditionOpMessage(e), Subclause("30.4.4.1"));
      }
      CheckConditionExpr(e->lhs, loc, port_map, diag);
      return;
    case ExprKind::kBinary:
      if (!IsAllowedConditionOp(e->op)) {
        diag.Error(loc, ConditionOpMessage(e), Subclause("30.4.4.1"));
      }
      CheckConditionExpr(e->lhs, loc, port_map, diag);
      CheckConditionExpr(e->rhs, loc, port_map, diag);
      return;
    case ExprKind::kTernary:
      CheckConditionExpr(e->condition, loc, port_map, diag);
      CheckConditionExpr(e->true_expr, loc, port_map, diag);
      CheckConditionExpr(e->false_expr, loc, port_map, diag);
      return;
    case ExprKind::kSelect:
      CheckConditionExpr(e->base, loc, port_map, diag);
      CheckConditionExpr(e->index, loc, port_map, diag);
      CheckConditionExpr(e->index_end, loc, port_map, diag);
      return;
    case ExprKind::kConcatenation:
      for (auto* el : e->elements) CheckConditionExpr(el, loc, port_map, diag);
      return;
    case ExprKind::kReplicate:
      CheckConditionExpr(e->repeat_count, loc, port_map, diag);
      for (auto* el : e->elements) CheckConditionExpr(el, loc, port_map, diag);
      return;
    default:
      return;
  }
}

void CheckItemConditionExpr(const SpecifyItem* si, const PortMap& port_map,
                            DiagEngine& diag) {
  if (si->kind != SpecifyItemKind::kPathDecl) return;
  if (si->path.condition == nullptr) return;
  CheckConditionExpr(si->path.condition, si->loc, port_map, diag);
}

void ValidateConditionExprs(const ModuleDecl* mod, const PortMap& port_map,
                            DiagEngine& diag) {
  for (auto* item : mod->items) {
    if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
    for (auto* si : item->specify_items) {
      CheckItemConditionExpr(si, port_map, diag);
    }
  }
}

void CheckPulseControlTerminals(const SpecifyItem* si, const PortMap& port_map,
                                DiagEngine& diag) {
  if (si->kind != SpecifyItemKind::kSpecparam || !si->is_pathpulse) return;
  auto in_it = port_map.find(si->pathpulse_input);
  if (in_it != port_map.end() &&
      in_it->second->direction == Direction::kOutput) {
    diag.Error(si->loc,
               std::format("PATHPULSE$ input terminal '{}' must be an input or "
                           "inout port",
                           si->pathpulse_input),
               Subclause("30.4.1"));
  }
  auto out_it = port_map.find(si->pathpulse_output);
  if (out_it != port_map.end() &&
      out_it->second->direction == Direction::kInput) {
    diag.Error(si->loc,
               std::format("PATHPULSE$ output terminal '{}' must be an output "
                           "or inout port",
                           si->pathpulse_output),
               Subclause("30.4.1"));
  }
}

void ValidatePulseControlTerminals(const ModuleDecl* mod,
                                   const PortMap& port_map, DiagEngine& diag) {
  for (auto* item : mod->items) {
    if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
    for (auto* si : item->specify_items) {
      CheckPulseControlTerminals(si, port_map, diag);
    }
  }
}

}  // namespace delta
