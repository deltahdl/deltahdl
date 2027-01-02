#include <cstddef>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/assertion_body_slots.h"
#include "elaborator/elaborator_call_targets_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

void HideNames(const std::unordered_set<std::string_view>& names,
               DataScope& scope) {
  static const DataType kUntyped = {};
  for (const std::string_view kName : names)
    scope.blocks.emplace_back(kName, DeclaredVar{&kUntyped, nullptr, nullptr});
}

void DeclareFormals(const std::vector<FunctionArg>& formals, DataScope& scope) {
  for (const FunctionArg& formal : formals) {
    scope.blocks.emplace_back(
        formal.name, DeclaredVar{&formal.data_type, &formal.unpacked_dims,
                                 scope.local_sites.Innermost()});
  }
}

class MemberReporter {
 public:
  MemberReporter(DataScope& scope, DiagEngine& diag)
      : scope_(scope), diag_(diag), outer_(scope.blocks.size()) {}
  ~MemberReporter() { scope_.blocks.resize(outer_); }
  MemberReporter(const MemberReporter&) = delete;
  MemberReporter& operator=(const MemberReporter&) = delete;

  void operator()(const Expr* e) const {
    ReportMissingMembersIn(e, scope_, diag_);
  }

  void Events(const std::vector<EventExpr>& events) const {
    for (const EventExpr& event : events) {
      (*this)(event.signal);
      (*this)(event.iff_condition);
    }
  }

  void Covergroup(const CovergroupDecl& group) const {
    DeclareFormals(group.formals, scope_);
    DeclareFormals(group.event.sample_formals, scope_);
    Events(group.event.clocking);
    for (const CoverageSpecOrOption& item : group.items) {
      if (item.cover_point == nullptr) continue;
      (*this)(item.cover_point->expr);
      (*this)(item.cover_point->iff);
    }
  }

  void Declaration(ModuleItem& item) const {
    HideNames(AssertionBoundNames(&item), scope_);
    Events(item.seq_clock);
    Events(item.prop_clock);
    (*this)(item.prop_disable_iff);
    ForEachBodySlot(item.seq_linear, *this);
    if (item.prop_body_tree != nullptr)
      ForEachTreeSlot(item.prop_body_tree, *this);
  }

 private:
  DataScope& scope_;
  DiagEngine& diag_;
  std::size_t outer_;
};

}  // namespace

SitedType DeclaredType(const Expr& root, const DataScope& scope) {
  if (root.kind == ExprKind::kMemberAccess)
    return HeldPropertyType(root, scope);
  const DeclaredVar* var = scope.DeclaredBy(root);
  if (var == nullptr || scope.local_types.contains(var->type->type_name))
    return {};
  return {var->type, scope.SiteOf(*var), var->Dims()};
}

void ReportMissingMembersIn(const Expr* e, DataScope& scope, DiagEngine& diag) {
  if (e == nullptr) return;
  if (e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution) {
    ReportUndeclaredAggregateMember(
        *e, scope.unit,
        [&scope](const Expr& root) { return DeclaredType(root, scope); }, diag);
  }
  ForEachExprChild(e, [&](const Expr* child) {
    if (child != e->with_expr) ReportMissingMembersIn(child, scope, diag);
  });
  if (e->with_expr == nullptr) return;
  const std::size_t kOuter = scope.blocks.size();
  HideNames({NameGiven(*e, 0, "item")}, scope);
  ReportMissingMembersIn(e->with_expr, scope, diag);
  scope.blocks.resize(kOuter);
}

void ReportMissingMembersOf(ModuleItem& item, DataScope& scope,
                            DiagEngine& diag) {
  const MemberReporter kReport(scope, diag);
  for (const Expr* e : {item.init_expr, item.assign_lhs, item.assign_rhs})
    kReport(e);
  for (const auto& port : item.inst_ports) kReport(port.second);
  for (const Expr* terminal : item.gate_terminals) kReport(terminal);
  kReport.Events(item.sensitivity);
  kReport.Events(item.clocking_event);
  for (const ClockingSignalDecl& signal : item.clocking_signals)
    kReport(signal.hier_expr);
  if (item.covergroup != nullptr) kReport.Covergroup(*item.covergroup);
  if (item.kind == ModuleItemKind::kSequenceDecl ||
      item.kind == ModuleItemKind::kPropertyDecl)
    kReport.Declaration(item);
}

void ReportMissingMembersOfAssertion(const Stmt& stmt, DataScope& scope,
                                     DiagEngine& diag) {
  const MemberReporter kReport(scope, diag);
  kReport.Events(stmt.assert_clock);
  kReport(stmt.assert_disable_iff);
  if (stmt.assert_sequence != nullptr)
    kReport.Declaration(*stmt.assert_sequence);
  if (stmt.assert_property == nullptr) return;
  std::unordered_set<std::string_view> locals;
  CollectTreeLocals(stmt.assert_property, locals);
  HideNames(locals, scope);
  ForEachTreeSlot(stmt.assert_property, kReport);
}

}  // namespace delta
