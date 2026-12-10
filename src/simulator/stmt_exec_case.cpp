#include <algorithm>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/evaluation.h"
#include "simulator/evaluation_internal.h"
#include "simulator/exec_task.h"
#include "simulator/pattern_match.h"
#include "simulator/sim_context.h"
#include "simulator/stmt_exec.h"
#include "simulator/stmt_exec_internal.h"
#include "simulator/stmt_result.h"

namespace delta {

static void CaseBitAt(const Logic4Vec& v, uint32_t i, bool sign_ext,
                      uint64_t& a, uint64_t& b) {
  uint32_t src = i;
  if (i >= v.width) {
    if (!sign_ext || v.width == 0) {
      a = 0;
      b = 0;
      return;
    }
    src = v.width - 1;
  }
  uint32_t wi = src / 64;
  uint32_t bi = src % 64;
  a = (wi < v.nwords) ? ((v.words[wi].aval >> bi) & 1U) : 0;
  b = (wi < v.nwords) ? ((v.words[wi].bval >> bi) & 1U) : 0;
}

static bool BitIsZ(uint64_t a, uint64_t b) { return a == 0 && b == 1; }

static bool BitIsXZ(uint64_t, uint64_t b) { return b == 1; }

using BitPredicate = bool (*)(uint64_t, uint64_t);

static bool CaseDontCareMatch(const Logic4Vec& sel, const Logic4Vec& pat,
                              BitPredicate skip_bit) {
  uint32_t width = (sel.width > pat.width) ? sel.width : pat.width;
  bool sign_ext = sel.is_signed && pat.is_signed;
  for (uint32_t i = 0; i < width; ++i) {
    uint64_t sa = 0;
    uint64_t sb = 0;
    uint64_t pa = 0;
    uint64_t pb = 0;
    CaseBitAt(sel, i, sign_ext, sa, sb);
    CaseBitAt(pat, i, sign_ext, pa, pb);
    if (skip_bit(sa, sb) || skip_bit(pa, pb)) continue;
    if (sa != pa || sb != pb) return false;
  }
  return true;
}

static bool CasexMatch(const Logic4Vec& sel, const Logic4Vec& pat) {
  return CaseDontCareMatch(sel, pat, BitIsXZ);
}

static bool CasezMatch(const Logic4Vec& sel, const Logic4Vec& pat) {
  return CaseDontCareMatch(sel, pat, BitIsZ);
}

static bool CaseInsidePatternMatch(const Logic4Vec& sel, const Expr* pat,
                                   SimContext& ctx, Arena& arena) {
  return EvalInsideElement(sel, pat, ctx, arena) == 1;
}

bool CaseExactMatch(const Logic4Vec& sel, const Logic4Vec& pat) {
  uint32_t width = (sel.width > pat.width) ? sel.width : pat.width;
  bool sign_ext = sel.is_signed && pat.is_signed;
  for (uint32_t i = 0; i < width; ++i) {
    uint64_t sa = 0;
    uint64_t sb = 0;
    uint64_t pa = 0;
    uint64_t pb = 0;
    CaseBitAt(sel, i, sign_ext, sa, sb);
    CaseBitAt(pat, i, sign_ext, pa, pb);
    if (sa != pa || sb != pb) return false;
  }
  return true;
}

static bool CaseMatchesMatch(const Logic4Vec& sel, const Logic4Vec& pat,
                             TokenKind case_kind) {
  if (case_kind == TokenKind::kKwCasex) return CasexMatch(sel, pat);
  if (case_kind == TokenKind::kKwCasez) return CasezMatch(sel, pat);
  return CaseExactMatch(sel, pat);
}

static bool CaseMatchesValueMatch(const Logic4Vec& value,
                                  const Logic4Vec& constant,
                                  TokenKind case_kind, Arena& arena) {
  if (constant.fills_width && constant.width < value.width)
    return CaseMatchesMatch(
        value, FillUnbasedUnsized(constant, value.width, arena), case_kind);
  return CaseMatchesMatch(value, constant, case_kind);
}

struct CaseSubject {
  Logic4Vec sel;
  PatternSubject pattern;
  std::optional<std::vector<PatternBinding>> bound;
  CaseLength length;
};

void IncludeInCaseLength(const Expr* e, SimContext& ctx, CaseLength& length) {
  length.width = std::max(length.width, SimSelfWidth(e, ctx));
  length.all_signed = length.all_signed && SimSelfSigned(e, ctx);
}

static void SizeCaseStatement(const Stmt* stmt, SimContext& ctx,
                              CaseSubject& cs) {
  IncludeInCaseLength(stmt->condition, ctx, cs.length);
  for (const auto& item : stmt->case_items) {
    for (const Expr* pat : item.patterns) {
      IncludeInCaseLength(pat, ctx, cs.length);
    }
  }
}

Logic4Vec CaseOperandValue(const Expr* e, const CaseLength& length,
                           SimContext& ctx, Arena& arena) {
  Logic4Vec v = EvalExpr(e, ctx, arena, length.width);
  if (v.is_real || v.is_string) return v;
  if (v.fills_width && v.width < length.width)
    return FillUnbasedUnsized(v, length.width, arena);
  if (length.all_signed) return v;
  v.is_signed = false;
  return v.width < length.width ? ExtendVec(v, length.width, false, arena) : v;
}

static bool FiltersHold(const Expr* e, const Expr* pattern, SimContext& ctx,
                        Arena& arena) {
  if (e == pattern) return true;
  if (e->kind == ExprKind::kBinary && e->op == TokenKind::kAmpAmpAmp) {
    return FiltersHold(e->lhs, pattern, ctx, arena) &&
           EvalExpr(e->rhs, ctx, arena).IsTruthy();
  }
  return EvalExpr(e, ctx, arena).IsTruthy();
}

static bool CaseMatchesPatternMatch(CaseSubject& cs, const Expr* pat_expr,
                                    SimContext& ctx, Arena& arena,
                                    TokenKind case_kind) {
  const Expr* pattern = pat_expr;
  while (pattern->kind == ExprKind::kBinary &&
         pattern->op == TokenKind::kAmpAmpAmp) {
    pattern = pattern->lhs;
  }
  std::vector<PatternBinding> bindings;
  PatternMatchEnv env{case_kind, CaseMatchesValueMatch, ctx, arena, bindings};
  if (!MatchPattern(pattern, cs.pattern, env)) return false;
  bool scoped = !bindings.empty() && pattern != pat_expr;
  if (scoped) {
    ctx.PushScope();
    InstallPatternBindings(bindings, ctx);
  }
  bool holds = FiltersHold(pat_expr, pattern, ctx, arena);
  if (scoped) ctx.PopScope();
  if (holds && !cs.bound) cs.bound = std::move(bindings);
  return holds;
}

static bool CaseItemMatches(const Logic4Vec& sel, const Logic4Vec& pat,
                            TokenKind case_kind) {
  if (case_kind == TokenKind::kKwCasex) return CasexMatch(sel, pat);
  if (case_kind == TokenKind::kKwCasez) return CasezMatch(sel, pat);
  return CaseExactMatch(sel, pat);
}

static bool SelectsByType(const Stmt* stmt) {
  return !stmt->case_inside && !stmt->case_matches &&
         stmt->condition != nullptr &&
         stmt->condition->kind == ExprKind::kTypeRef;
}

static bool CasePatternMatch(CaseSubject& cs, const Expr* pat, const Stmt* stmt,
                             SimContext& ctx, Arena& arena) {
  if (SelectsByType(stmt)) return ctx.TypeRefCompareHere(pat).value_or(false);
  if (stmt->case_inside) return CaseInsidePatternMatch(cs.sel, pat, ctx, arena);
  if (stmt->case_matches)
    return CaseMatchesPatternMatch(cs, pat, ctx, arena, stmt->case_kind);
  return CaseItemMatches(cs.sel, CaseOperandValue(pat, cs.length, ctx, arena),
                         stmt->case_kind);
}

static bool CaseItemHasMatch(CaseSubject& cs, const CaseItem& item,
                             const Stmt* stmt, SimContext& ctx, Arena& arena) {
  for (auto* pat : item.patterns) {
    if (CasePatternMatch(cs, pat, stmt, ctx, arena)) return true;
  }
  return false;
}

static const Stmt* FindCaseDefault(const Stmt* stmt) {
  for (const auto& item : stmt->case_items) {
    if (item.is_default) return item.body;
  }
  return nullptr;
}

struct UniqueCaseResult {
  const Stmt* first_match_body = nullptr;
  int match_count = 0;
  bool has_default = false;
};

static UniqueCaseResult ScanUniqueCaseItems(CaseSubject& cs, const Stmt* stmt,
                                            SimContext& ctx, Arena& arena) {
  UniqueCaseResult result;
  for (const auto& item : stmt->case_items) {
    if (item.is_default) {
      result.has_default = true;
      continue;
    }
    if (CaseItemHasMatch(cs, item, stmt, ctx, arena)) {
      result.match_count++;
      if (!result.first_match_body) result.first_match_body = item.body;
    }
  }
  return result;
}

static const Stmt* SelectUniqueCaseBody(const Stmt* stmt, CaseSubject& cs,
                                        CaseQualifier qual, SimContext& ctx,
                                        Arena& arena) {
  auto info = ScanUniqueCaseItems(cs, stmt, ctx, arena);
  if (info.match_count > 1) {
    ctx.AddPendingViolation(stmt->range.start,
                            "unique case: multiple items matched",
                            Subclause("12.5.3.1"), qual);
  }
  if (info.first_match_body) return info.first_match_body;
  const Stmt* default_body = FindCaseDefault(stmt);
  if (default_body) return default_body;
  if (!info.has_default && qual == CaseQualifier::kUnique) {
    ctx.AddPendingViolation(stmt->range.start,
                            "unique case: no matching item found",
                            Subclause("12.5.3.1"), qual);
  }
  return nullptr;
}

static const Stmt* SelectStandardCaseBody(const Stmt* stmt, CaseSubject& cs,
                                          CaseQualifier qual, SimContext& ctx,
                                          Arena& arena) {
  for (const auto& item : stmt->case_items) {
    if (item.is_default) continue;
    if (CaseItemHasMatch(cs, item, stmt, ctx, arena)) return item.body;
  }
  const Stmt* default_body = FindCaseDefault(stmt);
  if (default_body) return default_body;
  if (qual == CaseQualifier::kPriority) {
    ctx.AddPendingViolation(stmt->range.start,
                            "priority case: no matching item found",
                            Subclause("12.5.3.1"), qual);
  }
  return nullptr;
}

CaseSelection SelectCaseItem(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  auto qual = stmt->qualifier;
  CaseSubject cs;
  if (stmt->case_matches) {
    cs.pattern = PatternSubjectOf(stmt->condition, ctx, arena);
    cs.sel = cs.pattern.value;
  } else if (stmt->case_inside) {
    cs.sel = EvalExpr(stmt->condition, ctx, arena);
  } else if (!SelectsByType(stmt)) {
    SizeCaseStatement(stmt, ctx, cs);
    cs.sel = CaseOperandValue(stmt->condition, cs.length, ctx, arena);
  }
  CaseSelection chosen;
  if (qual == CaseQualifier::kUnique || qual == CaseQualifier::kUnique0) {
    chosen.body = SelectUniqueCaseBody(stmt, cs, qual, ctx, arena);
  } else {
    chosen.body = SelectStandardCaseBody(stmt, cs, qual, ctx, arena);
  }
  if (cs.bound) chosen.bindings = std::move(*cs.bound);
  return chosen;
}

ExecTask ExecCase(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  bool labeled = !stmt->label.empty();
  if (labeled) ctx.PushStaticScope(ctx.StmtFrameName(stmt));
  CaseSelection chosen = SelectCaseItem(stmt, ctx, arena);
  StmtResult r = StmtResult::kDone;
  if (chosen.body != nullptr) {
    bool scoped = !chosen.bindings.empty();
    if (scoped) {
      ctx.PushScope();
      InstallPatternBindings(chosen.bindings, ctx);
    }
    r = co_await ExecStmt(chosen.body, ctx, arena);
    if (scoped) ctx.PopScope();
  }
  if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
  co_return r;
}

}  // namespace delta
