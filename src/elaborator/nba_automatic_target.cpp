#include "elaborator/nba_automatic_target.h"

#include <algorithm>
#include <format>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

const AutoVarRule& RuleIn(const NameScope& scope) {
  const NameScope& body = BodyAround(scope);
  if (body.owner == nullptr) return kAutomaticVarInStaticScope;
  if (body.owner->kind == ModuleItemKind::kFunctionDecl) {
    return kAutomaticFunctionVar;
  }
  return IsAutomaticBody(body) ? kAutomaticTaskVar : kAutomaticVarInStaticScope;
}

bool HoldsItsMembers(const ScopedValue& value) {
  return value.kind == DataTypeKind::kStruct ||
         value.kind == DataTypeKind::kUnion;
}

class NbaAutomaticTargetWalk : public ScopedWalk {
 public:
  NbaAutomaticTargetWalk(const CompilationUnit& unit, DiagEngine& diag)
      : ScopedWalk(unit), diag_(diag) {}

 private:
  void VisitExpr(const Expr&, const NameScope&) override {}

  void VisitType(const DataType&, SourceLoc, const NameScope&) override {}

  void VisitClass(const ClassDecl&, const NameScope&) override {}

  void VisitStmt(const Stmt& s, const NameScope& scope) override {
    if (s.kind != StmtKind::kNonblockingAssign ||
        !WritesAutomatic(*s.lhs, scope) || !reported_.insert(&s).second) {
      return;
    }
    const AutoVarRule& rule = RuleIn(scope);
    diag_.Error(s.range.start,
                std::format("{} in nonblocking assignment", rule.variable),
                rule.subclause);
  }

  bool WritesAutomatic(const Expr& target, const NameScope& scope) const {
    if (target.kind == ExprKind::kConcatenation ||
        target.kind == ExprKind::kAssignmentPattern) {
      return std::ranges::any_of(target.elements, [&](const Expr* part) {
        return WritesAutomatic(*part, scope);
      });
    }
    if (target.kind == ExprKind::kSelect) {
      return WritesAutomatic(*target.base, scope);
    }
    if (target.kind == ExprKind::kMemberAccess) {
      return WritesAutomatic(*target.lhs, scope) &&
             HoldsItsMembers(Scopes().ValueOf(*target.lhs, scope));
    }
    return target.kind == ExprKind::kIdentifier &&
           target.scope_prefix.empty() &&
           Scopes().SymbolNamed(target.text, scope).is_automatic;
  }

  DiagEngine& diag_;
  std::unordered_set<const Stmt*> reported_;
};

}  // namespace

void ReportNbaAutomaticTargets(const CompilationUnit& unit,
                               const std::vector<RtlirModule*>& tops,
                               DiagEngine& diag) {
  NbaAutomaticTargetWalk(unit, diag).WalkElaborated(unit, tops);
}

}  // namespace delta
