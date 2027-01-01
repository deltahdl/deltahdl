#include "elaborator/unpacked_dim_reads.h"

#include <format>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/bound_reads.h"
#include "elaborator/constant_function_calls.h"
#include "elaborator/packed_bound_rules.h"
#include "elaborator/queue_dim.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

class UnpackedDimWalk : public ScopedWalk {
 public:
  UnpackedDimWalk(const CompilationUnit& unit, OpenPackedBounds& open,
                  DiagEngine& diag)
      : ScopedWalk(unit),
        open_(open),
        diag_(diag),
        functions_(ScopesForLocals()) {}

 private:
  void VisitExpr(const Expr&, const NameScope&) override {}

  void VisitType(const DataType&, SourceLoc, const NameScope&) override {}

  void VisitClass(const ClassDecl&, const NameScope&) override {}

  void VisitUnpackedDim(const Expr& dim, const NameScope& scope) override {
    const bool kIsQueue = IsQueueDim(&dim);
    const std::string_view kRule = kIsQueue ? "7.10" : "7.4.2";
    const Expr* const kBound = kIsQueue ? dim.rhs : &dim;
    BoundReads reads;
    CollectBoundReads(kBound, scope, Scopes(), reads);
    for (const Expr* read : reads.not_constant)
      ReportReadInUnpackedDim(*read, kRule, diag_);
    for (const Expr* formal : reads.checker_formals) {
      open_[ItemsAround(scope)].push_back(
          {.unpacked_read = formal, .unpacked_rule = kRule});
    }
    if (functions_.CallsNonConstantFunction(kBound, scope)) {
      diag_.ErrorOnce(dim.range.start,
                      "unpacked dimension calls a function that is no constant "
                      "function, so the dimension is not a constant expression",
                      Subclause(kRule));
    }
  }

  OpenPackedBounds& open_;
  DiagEngine& diag_;
  ConstantFunctionCalls functions_;
};

}  // namespace

void ReportReadInUnpackedDim(const Expr& read, std::string_view rule,
                             DiagEngine& diag) {
  const bool kIsCall = read.kind == ExprKind::kSystemCall;
  diag.ErrorOnce(
      read.range.start,
      std::format("unpacked dimension {} '{}', which is no constant{}, so the "
                  "dimension is not a constant expression",
                  kIsCall ? "calls" : "reads",
                  kIsCall ? read.callee : read.text,
                  kIsCall ? " system function" : ""),
      Subclause(rule));
}

void ReportReadsInUnpackedDims(const CompilationUnit& unit,
                               OpenPackedBounds& open, DiagEngine& diag) {
  UnpackedDimWalk(unit, open, diag).WalkUnit(unit);
}

}  // namespace delta
