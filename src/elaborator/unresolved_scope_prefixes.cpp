#include "elaborator/unresolved_scope_prefixes.h"

#include <cstdint>
#include <format>
#include <set>
#include <string_view>
#include <tuple>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/std_package.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool NamesAScopeOfItsOwn(std::string_view name) {
  return name.starts_with('$') || name == "local" || name == "std";
}

bool CanPrefixAScope(const ValueSymbol& symbol) {
  switch (symbol.kind) {
    case SymbolKind::kType:
    case SymbolKind::kClass:
      return true;
    case SymbolKind::kOther:
      return symbol.constant != ConstantKind::kSpecparam;
    default:
      return false;
  }
}

class ScopePrefixWalk : public ScopedWalk {
 public:
  ScopePrefixWalk(const CompilationUnit& unit, DiagEngine& diag)
      : ScopedWalk(unit), diag_(diag) {}

 private:
  void VisitExpr(const Expr& e, const NameScope& scope) override {
    if (e.kind != ExprKind::kMemberAccess || !e.is_scope_resolution ||
        e.lhs->kind != ExprKind::kIdentifier || !e.lhs->scope_prefix.empty()) {
      return;
    }
    Judge(e.lhs->text, e.lhs->range.start, scope);
  }

  void VisitType(const DataType& type, SourceLoc loc,
                 const NameScope& scope) override {
    const std::string_view kPrefix = type.outer_scope_names.empty()
                                         ? type.scope_name
                                         : type.outer_scope_names.front();
    if (!kPrefix.empty()) Judge(kPrefix, loc, scope);
  }

  void VisitClass(const ClassDecl&, const NameScope&) override {}

  bool NamesAScope(std::string_view prefix, const NameScope& scope) const {
    if (NamesAScopeOfItsOwn(prefix) || Scopes().DeclaresPackage(prefix)) {
      return true;
    }
    const NameScope& where =
        Scopes().Declares(prefix, scope) ? scope : Scopes().Unit();
    return Scopes().Declares(prefix, where)
               ? CanPrefixAScope(Scopes().SymbolNamed(prefix, where))
               : IsStdPackageSystemType(prefix);
  }

  void Judge(std::string_view prefix, SourceLoc loc, const NameScope& scope) {
    if (NamesAScope(prefix, scope) ||
        !reported_.emplace(loc.file_id, loc.line, loc.column).second) {
      return;
    }
    diag_.Error(
        loc,
        std::format("reference to unresolved package or scope '{}'", prefix),
        Subclause("26.3"));
  }

  DiagEngine& diag_;
  std::set<std::tuple<uint32_t, uint32_t, uint32_t>> reported_;
};

}  // namespace

void ReportUnresolvedScopePrefixes(const CompilationUnit& unit,
                                   DiagEngine& diag) {
  ScopePrefixWalk(unit, diag).WalkUnit(unit);
}

}  // namespace delta
