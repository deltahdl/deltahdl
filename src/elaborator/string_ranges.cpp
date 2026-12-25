#include "elaborator/string_ranges.h"

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

class StringRangeWalk : public ScopedWalk {
 public:
  StringRangeWalk(const CompilationUnit& unit, DiagEngine& diag)
      : ScopedWalk(unit), diag_(diag) {}

 private:
  void VisitExpr(const Expr& e, const NameScope& scope) override {
    if (e.kind != ExprKind::kSelect || e.base == nullptr ||
        e.index_end == nullptr) {
      return;
    }
    const ScopedValue kFrom = Scopes().ValueOf(*e.base, scope);
    if (kFrom.kind != DataTypeKind::kString || kFrom.dims != 0 ||
        kFrom.overridable) {
      return;
    }
    diag_.Error(e.range.start,
                "a string is selected from one character at a time, and no "
                "range of it may be selected",
                Subclause("6.16"));
  }

  void VisitType(const DataType&, SourceLoc, const NameScope&) override {}

  void VisitClass(const ClassDecl&, const NameScope&) override {}

  DiagEngine& diag_;
};

}  // namespace

void ReportRangesOfStrings(const CompilationUnit& unit, DiagEngine& diag) {
  StringRangeWalk(unit, diag).WalkUnit(unit);
}

}  // namespace delta
