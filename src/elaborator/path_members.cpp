#include "elaborator/path_members.h"

#include <algorithm>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/operand_bits.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool HoldsStructures(const ScopedValue& value) {
  const bool kStructure =
      value.kind == DataTypeKind::kStruct || value.kind == DataTypeKind::kUnion;
  return kStructure && value.dims == 0;
}

class PathMemberWalk : public ScopedWalk {
 public:
  PathMemberWalk(const CompilationUnit& unit, DiagEngine& diag)
      : ScopedWalk(unit), diag_(diag) {}

 private:
  bool StartsInLaterData(const Expr& path, const NameScope& scope) const {
    const Expr* first = RootOfOperand(&path);
    if (first->kind != ExprKind::kIdentifier) return false;
    const ValueSymbol kNamed = Scopes().SymbolNamedBy(*first, scope);
    return kNamed.kind == SymbolKind::kData && kNamed.declared_at.IsValid() &&
           PrecedesInText(first->range.start, kNamed.declared_at);
  }

  void VisitExpr(const Expr& e, const NameScope& scope) override {
    if (e.kind != ExprKind::kMemberAccess || e.is_scope_resolution ||
        e.rhs->text == "rand_mode") {
      return;
    }
    if (StartsInLaterData(e, scope)) return;
    const ScopedValue kHolder = Scopes().ValueOf(*e.lhs, scope);
    if (!HoldsStructures(kHolder) || kHolder.index_method == e.rhs->text)
      return;
    if (kHolder.packed != 0) {
      ReportMemberOfPackedArray(e, diag_);
    } else if (!std::ranges::contains(*kHolder.members, e.rhs->text,
                                      &StructMember::name)) {
      ReportNoMember(e, *kHolder.written, kHolder.type_name, diag_);
    }
  }

  void VisitType(const DataType&, SourceLoc, const NameScope&) override {}

  void VisitClass(const ClassDecl&, const NameScope&) override {}

  DiagEngine& diag_;
};

}  // namespace

void ReportMissingMembersBehindPaths(const CompilationUnit& unit,
                                     const std::vector<RtlirModule*>& tops,
                                     DiagEngine& diag) {
  PathMemberWalk(unit, diag).WalkElaborated(unit, tops);
}

}  // namespace delta
