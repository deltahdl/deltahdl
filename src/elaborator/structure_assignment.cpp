#include "elaborator/structure_assignment.h"

#include <format>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/argument_place.h"
#include "elaborator/expression_spelling.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/specialization_comparison.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct Side {
  ScopedValue value;
  std::string_view name;
  const Expr* written = nullptr;
};

bool IsUnpackedStructure(const ScopedValue& value) {
  const bool kStructure =
      value.kind == DataTypeKind::kStruct || value.kind == DataTypeKind::kUnion;
  return kStructure && value.dims == 0 && value.packed == 0 &&
         !value.overridable && !value.written->is_packed &&
         !value.written->is_soft;
}

std::string TypeLabel(const Side& side, bool by_its_value) {
  const bool kNamed = !side.value.type_name.empty();
  if (kNamed && !by_its_value) return std::format("'{}'", side.value.type_name);
  const bool kAnonymous =
      !kNamed && side.value.written->origin.specialization == nullptr;
  return std::format("the {}type of '{}'", kAnonymous ? "anonymous " : "",
                     side.written == nullptr ? std::string(side.name)
                                             : Spelling(*side.written));
}

class StructureAssignmentWalk : public ScopedWalk {
 public:
  StructureAssignmentWalk(const CompilationUnit& unit,
                          const ConstantsOfDesign& constants, DiagEngine& diag)
      : ScopedWalk(unit), diag_(diag), specializations_(Scopes(), constants) {}

 private:
  void VisitExpr(const Expr&, const NameScope&) override {}

  void VisitType(const DataType&, SourceLoc, const NameScope&) override {}

  void VisitClass(const ClassDecl&, const NameScope&) override {}

  void VisitStmt(const Stmt& s, const NameScope& scope) override {
    if (s.kind == StmtKind::kBlockingAssign ||
        s.kind == StmtKind::kNonblockingAssign) {
      Check(SideOf(*s.lhs, scope), SideOf(*s.rhs, scope), s.range.start);
    } else if (s.kind == StmtKind::kVarDecl && s.var_init != nullptr) {
      Check(Declared(s.var_name, scope), SideOf(*s.var_init, scope),
            s.range.start);
    }
  }

  void VisitItem(const ModuleItem& item, const NameScope& scope) override {
    if (item.kind == ModuleItemKind::kContAssign) {
      Check(SideOf(*item.assign_lhs, scope), SideOf(*item.assign_rhs, scope),
            item.loc);
    } else if (item.kind == ModuleItemKind::kVarDecl &&
               item.init_expr != nullptr) {
      Check(Declared(item.name, scope), SideOf(*item.init_expr, scope),
            item.loc);
    }
  }

  Side SideOf(const Expr& e, const NameScope& scope) const {
    return {.value = Scopes().ValueOf(e, scope), .name = {}, .written = &e};
  }

  Side Declared(std::string_view name, const NameScope& scope) const {
    return {.value = Scopes().ValueNamed(name, scope),
            .name = name,
            .written = nullptr};
  }

  void Check(const Side& target, const Side& source, SourceLoc loc) {
    if (!IsUnpackedStructure(target.value) ||
        !IsUnpackedStructure(source.value) ||
        !specializations_.AreOtherDeclarations(InItsInstance(target.value),
                                               InItsInstance(source.value)) ||
        !reported_
             .insert(std::format("{}:{}:{}", loc.file_id, loc.line, loc.column))
             .second) {
      return;
    }
    const bool kOneName = target.value.type_name == source.value.type_name;
    diag_.Error(
        loc,
        std::format("assignment between non-equivalent aggregate types "
                    "{} and {}",
                    TypeLabel(target, kOneName), TypeLabel(source, kOneName)),
        Subclause("6.22.2"));
  }

  TypeInInstance InItsInstance(const ScopedValue& value) const {
    return {value, value.instance == nullptr ? Elaborated() : value.instance};
  }

  DiagEngine& diag_;
  SpecializationComparison specializations_;
  std::unordered_set<std::string> reported_;
};

}  // namespace

void ReportUnlikeStructureAssignments(const CompilationUnit& unit,
                                      const std::vector<RtlirModule*>& tops,
                                      const ConstantsOfDesign& constants,
                                      DiagEngine& diag) {
  StructureAssignmentWalk(unit, constants, diag).WalkElaborated(unit, tops);
}

}  // namespace delta
