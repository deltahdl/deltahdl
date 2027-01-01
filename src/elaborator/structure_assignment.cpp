#include "elaborator/structure_assignment.h"

#include <format>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/expression_spelling.h"
#include "elaborator/rtlir.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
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

auto PlaceOf(const ScopedValue& structure) {
  const SourceLoc& at = structure.written->decl_loc;
  return std::make_tuple(at.file_id, at.line, at.column);
}

std::string TypeLabel(const Side& side, bool by_its_value) {
  const bool kAnonymous = side.value.type_name.empty() &&
                          side.value.written->origin.specialization == nullptr;
  if (!kAnonymous && !by_its_value)
    return std::format("'{}'", side.value.type_name);
  return std::format("the {}type of '{}'", kAnonymous ? "anonymous " : "",
                     side.written == nullptr ? std::string(side.name)
                                             : Spelling(*side.written));
}

class StructureAssignmentWalk : public ScopedWalk {
 public:
  StructureAssignmentWalk(const CompilationUnit& unit, DiagEngine& diag)
      : ScopedWalk(unit), diag_(diag) {}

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
        !AreUnlike(target.value, source.value) ||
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

  bool AreUnlike(const ScopedValue& a, const ScopedValue& b) const {
    const bool kInClasses = a.where->cls != nullptr && b.where->cls != nullptr;
    return PlaceOf(a) != PlaceOf(b) || (kInClasses && a.where != b.where) ||
           AreKnownToDiffer(ArgumentsOf(a), ArgumentsOf(b));
  }

  KnownArguments ArgumentsOf(const ScopedValue& structure) const {
    const SpecializedScope* const kResolved =
        structure.written->origin.specialization;
    if (kResolved != nullptr) return ArgumentsKnown(*kResolved);
    if (structure.given == nullptr) return {};
    return ArgumentsKnown(*structure.where->cls,
                          {*structure.given, ConstantsSeenBy(structure)});
  }

  ScopeMap ConstantsSeenBy(const ScopedValue& value) const {
    std::vector<std::string_view> hiding;
    const NameScope* at = value.given_in;
    for (; at != nullptr && at->module == nullptr; at = at->outer) {
      for (const auto& [kName, kSymbol] : at->names) hiding.push_back(kName);
    }
    const RtlirModule* const kInstance =
        value.instance == nullptr ? Elaborated() : value.instance;
    ScopeMap constants;
    if (at == nullptr || kInstance == nullptr || at->module != kInstance->decl)
      return constants;
    BindModuleConstants(*kInstance, {}, constants);
    for (const std::string_view kName : hiding) constants.erase(kName);
    return constants;
  }

  DiagEngine& diag_;
  std::unordered_set<std::string> reported_;
};

}  // namespace

void ReportUnlikeStructureAssignments(const CompilationUnit& unit,
                                      const std::vector<RtlirModule*>& tops,
                                      DiagEngine& diag) {
  StructureAssignmentWalk(unit, diag).WalkElaborated(unit, tops);
}

}  // namespace delta
