#include <algorithm>
#include <array>
#include <cstddef>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/elaborator_validate_operations.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

void ElaboratorOperationRules::CheckBlockVarInitUnsizedInConcat(const Stmt* s) {
  if (s->kind != StmtKind::kVarDecl || s->var_init == nullptr) return;
  if (s->var_init->kind == ExprKind::kConcatenation &&
      !s->var_unpacked_dims.empty()) {
    for (auto* elem : s->var_init->elements) WalkExprForUnsizedInConcat(elem);
    return;
  }
  WalkExprForUnsizedInConcat(s->var_init);
}

void ElaboratorOperationRules::WalkItemsOrExprForUnsizedInConcat(
    const Expr* e, bool is_array_concat) {
  if (!is_array_concat) {
    WalkExprForUnsizedInConcat(e);
    return;
  }
  for (auto* elem : e->elements) WalkExprForUnsizedInConcat(elem);
}

void ElaboratorOperationRules::WalkStmtsForUnsizedInConcat(const Stmt* s) {
  if (!s) return;
  CheckBlockVarInitUnsizedInConcat(s);

  bool is_concat_assign = s->rhs && s->rhs->kind == ExprKind::kConcatenation &&
                          (s->kind == StmtKind::kBlockingAssign ||
                           s->kind == StmtKind::kNonblockingAssign);
  bool is_array_concat_rhs =
      is_concat_assign && IsUnpackedArrayConcatTarget(s->lhs);
  if (is_concat_assign && !is_array_concat_rhs && s->rhs->elements.empty() &&
      s->lhs->kind == ExprKind::kIdentifier) {
    diag_.Error(s->rhs->range.start,
                "an empty concatenation, {}, is assigned only to an unpacked "
                "array",
                Subclause("10.10"));
  }
  WalkItemsOrExprForUnsizedInConcat(s->rhs, is_array_concat_rhs);
  WalkExprForUnsizedInConcat(s->lhs);
  WalkItemsOrExprForUnsizedInConcat(
      s->expr, s->kind == StmtKind::kReturn && returns_unpacked_array_ &&
                   s->expr->kind == ExprKind::kConcatenation);
  WalkExprForUnsizedInConcat(s->condition);
  WalkExprForUnsizedInConcat(s->is_procedural_concurrent ? nullptr
                                                         : s->assert_expr);
  ReportUnsizedConcatItems(s->unsized_concat_items);
  WalkOtherStmtExprsForUnsizedInConcat(s);
  if (s->kind == StmtKind::kBlockItemDecl)
    WalkItemForUnsizedInConcat(s->decl_item);
  size_t mark = block_decls_.size();
  ForEachChildStmt(
      s, [this](Stmt* const& sub) { WalkStmtsForUnsizedInConcat(sub); });
  block_decls_.resize(mark);
  if (s->kind == StmtKind::kVarDecl) {
    WalkTypeForUnsizedInConcat(s->var_decl_type);
    block_decls_.push_back(
        ConcatDeclOf(s->var_name, s->var_unpacked_dims, s->var_decl_type));
  }
}

void ElaboratorOperationRules::WalkOtherStmtExprsForUnsizedInConcat(
    const Stmt* s) {
  const std::array<const Expr*, 6> kWalked = {
      s->condition, s->lhs, s->rhs, s->expr, s->assert_expr, s->var_init};
  ForEachChildExpr(s, [this, &kWalked](const Expr* e) {
    if (std::ranges::find(kWalked, e) == kWalked.end())
      WalkExprForUnsizedInConcat(e);
  });
}

void ElaboratorOperationRules::ValidateUnsizedInConcat(const ModuleDecl* decl) {
  concat_scope_ = decl;
  WalkScopeForUnsizedInConcat(decl->items, SiteKind::kModule);
  CheckHeaderParamsUnsizedInConcat({.values = decl->params,
                                    .types = decl->param_types,
                                    .dims = decl->param_port_unpacked_dims});
  for (const PortDecl& port : decl->ports) {
    WalkTypeForUnsizedInConcat(port.data_type);
    WalkExprForUnsizedInConcat(port.default_value);
  }
}

void ElaboratorOperationRules::ValidateUnsizedOutsideModules(
    const std::vector<RtlirModule*>& tops) {
  concat_scope_ = nullptr;
  concat_tops_ = &tops;
  const RtlirModule* outer = std::exchange(type_ref_mod_, nullptr);
  WalkScopeForUnsizedInConcat(unit_->cu_items, SiteKind::kUnit);
  for (const ClassDecl* cls : unit_->classes) WalkClassForUnsizedInConcat(cls);
  for (const PackageDecl* pkg : unit_->packages)
    WalkScopeForUnsizedInConcat(pkg->items, SiteKind::kPackage);
  type_ref_mod_ = outer;
  concat_tops_ = nullptr;
}

void ElaboratorOperationRules::EnterConcatScope(
    const std::vector<ModuleItem*>& items, SiteKind kind) {
  concat_items_ = &items;
  concat_site_kind_ = kind;
  concat_class_ = nullptr;
  concat_target_types_.clear();
  for (const auto* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl)
      concat_target_types_[item->name] = &item->data_type;
  }
}

void ElaboratorOperationRules::WalkScopeForUnsizedInConcat(
    const std::vector<ModuleItem*>& items, SiteKind kind) {
  EnterConcatScope(items, kind);
  for (const auto* item : items) WalkItemForUnsizedInConcat(item);
  WalkExternalConstraintsForUnsizedInConcat(kind == SiteKind::kUnit ? nullptr
                                                                    : &items);
}

void ElaboratorOperationRules::WalkExternalConstraintsForUnsizedInConcat(
    const std::vector<ModuleItem*>* scope) {
  for (const ExternalConstraintBlock& ext : unit_->external_constraints) {
    if (ext.scope_items != scope) continue;
    const ClassDecl* outer = std::exchange(
        concat_class_, ClassIn(*unit_, ConcatSite(), ext.class_name));
    WalkConstraintsForUnsizedInConcat(ext.body->constraint_items);
    concat_class_ = outer;
  }
}

void ElaboratorOperationRules::WalkItemForUnsizedInConcat(
    const ModuleItem* item) {
  const std::size_t kMark = block_decls_.size();
  if (IsProceduralItemKind(item->kind) && item->body)
    WalkStmtsForUnsizedInConcat(item->body);
  if (item->kind == ModuleItemKind::kContAssign)
    CheckContAssignUnsizedInConcat(item);
  CheckVarInitUnsizedInConcat(item);
  WalkTypeForUnsizedInConcat(item->data_type);
  WalkTypeForUnsizedInConcat(item->typedef_type);
  WalkDelaysAndTerminalsForUnsizedInConcat(item);
  WalkAssertionForUnsizedInConcat(item);
  WalkCovergroupForUnsizedInConcat(item->covergroup);
  WalkSpecifyForUnsizedInConcat(item);
  const ClassDecl* outer = concat_class_;
  if (const ClassDecl* owner = MethodOwnerOf(*item)) concat_class_ = owner;
  WalkSubroutineForUnsizedInConcat(item);
  concat_class_ = outer;
  if (item->kind == ModuleItemKind::kClassDecl)
    WalkClassForUnsizedInConcat(item->class_decl);
  WalkGenerateForUnsizedInConcat(item);
  block_decls_.resize(kMark);
}

const ClassDecl* ElaboratorOperationRules::MethodOwnerOf(
    const ModuleItem& sub) const {
  return sub.method_class.empty()
             ? nullptr
             : ClassIn(*unit_, ConcatSite(), sub.method_class);
}

void ElaboratorOperationRules::WalkSubroutineForUnsizedInConcat(
    const ModuleItem* sub) {
  const std::size_t kMark = block_decls_.size();
  returns_unpacked_array_ = !sub->return_array_dims.empty();
  WalkTypeForUnsizedInConcat(sub->return_type);
  for (const auto& arg : sub->func_args) {
    WalkTypeForUnsizedInConcat(arg.data_type);
    WalkExprForUnsizedInConcat(arg.default_value);
    block_decls_.push_back(
        ConcatDeclOf(arg.name, arg.unpacked_dims, arg.data_type));
  }
  for (const Stmt* s : sub->func_body_stmts) WalkStmtsForUnsizedInConcat(s);
  block_decls_.resize(kMark);
}

void ElaboratorOperationRules::WalkClassForUnsizedInConcat(
    const ClassDecl* cls) {
  const ClassDecl* outer = std::exchange(concat_class_, cls);
  CheckHeaderParamsUnsizedInConcat({.values = cls->params,
                                    .types = cls->param_types,
                                    .dims = cls->param_port_unpacked_dims});
  for (const ClassMember* member : cls->members)
    WalkClassMemberForUnsizedInConcat(member);
  concat_class_ = outer;
}

void ElaboratorOperationRules::WalkClassMemberForUnsizedInConcat(
    const ClassMember* member) {
  switch (member->kind) {
    case ClassMemberKind::kProperty:
      WalkTypeForUnsizedInConcat(member->data_type);
      CheckInitUnsizedInConcat(
          ConcatDeclOf(member->name, member->unpacked_dims, member->data_type),
          member->init_expr);
      return;
    case ClassMemberKind::kMethod:
      WalkSubroutineForUnsizedInConcat(member->method);
      return;
    case ClassMemberKind::kClassDecl:
      WalkClassForUnsizedInConcat(member->nested_class);
      return;
    case ClassMemberKind::kCovergroup:
      WalkCovergroupForUnsizedInConcat(member->covergroup);
      return;
    case ClassMemberKind::kConstraint:
      WalkConstraintsForUnsizedInConcat(member->constraint_items);
      return;
    default:
      WalkTypeForUnsizedInConcat(member->typedef_item->typedef_type);
      return;
  }
}

void ElaboratorOperationRules::WalkTypeForUnsizedInConcat(
    const DataType& type) {
  for (const StructMember& member : type.struct_members) {
    if (member.init_expr != nullptr &&
        walked_member_defaults_.insert(member.init_expr).second)
      CheckInitUnsizedInConcat(StructMemberDecl(member), member.init_expr);
    if (member.nested_type != nullptr)
      WalkTypeForUnsizedInConcat(*member.nested_type);
  }
}

void ElaboratorOperationRules::WalkConstraintsForUnsizedInConcat(
    const std::vector<ConstraintItem*>& items) {
  for (const ConstraintItem* item : items) {
    WalkExprForUnsizedInConcat(item->expr);
    for (const ConstraintDistItem& dist : item->dist) {
      const std::array<const Expr*, 5> kParts = {dist.value, dist.lo, dist.hi,
                                                 dist.tolerance, dist.weight};
      for (const Expr* part : kParts) WalkExprForUnsizedInConcat(part);
    }
    for (const Expr* member : item->exprs) WalkExprForUnsizedInConcat(member);
    for (const Expr* later : item->after) WalkExprForUnsizedInConcat(later);
    WalkConstraintsForUnsizedInConcat(item->body);
    WalkConstraintsForUnsizedInConcat(item->else_body);
  }
}

void ElaboratorOperationRules::WalkGenerateForUnsizedInConcat(
    const ModuleItem* item) {
  if (item->kind != ModuleItemKind::kGenerateIf &&
      item->kind != ModuleItemKind::kGenerateCase &&
      item->kind != ModuleItemKind::kGenerateFor)
    return;
  WalkStmtsForUnsizedInConcat(item->gen_init);
  WalkStmtsForUnsizedInConcat(item->gen_step);
  for (const ModuleItem* branch = item; branch != nullptr;
       branch = branch->gen_else) {
    WalkExprForUnsizedInConcat(branch->gen_cond);
    WalkGenerateBodyForUnsizedInConcat(branch->gen_body);
  }
  for (const GenerateCaseItem& choice : item->gen_case_items) {
    for (const Expr* pattern : choice.patterns)
      WalkExprForUnsizedInConcat(pattern);
    WalkGenerateBodyForUnsizedInConcat(choice.body);
  }
}

void ElaboratorOperationRules::WalkDelaysAndTerminalsForUnsizedInConcat(
    const ModuleItem* item) {
  const std::array<const Expr*, 9> kDelays = {
      item->assign_delay, item->assign_delay_fall, item->assign_delay_decay,
      item->net_delay,    item->net_delay_fall,    item->net_delay_decay,
      item->gate_delay,   item->gate_delay_fall,   item->gate_delay_decay};
  for (const Expr* delay : kDelays) WalkExprForUnsizedInConcat(delay);
  for (const Expr* terminal : item->gate_terminals)
    WalkExprForUnsizedInConcat(terminal);
  for (const auto& assign : item->defparam_assigns)
    WalkExprForUnsizedInConcat(assign.second);
}

void ElaboratorOperationRules::WalkAssertionForUnsizedInConcat(
    const ModuleItem* item) {
  ReportUnsizedConcatItems(item->unsized_concat_items);
  WalkStmtsForUnsizedInConcat(item->assert_pass_stmt);
  WalkStmtsForUnsizedInConcat(item->assert_fail_stmt);
  for (const Expr* value : item->prop_formal_defaults)
    WalkExprForUnsizedInConcat(value);
  WalkClockingForUnsizedInConcat(item);
}

void ElaboratorOperationRules::WalkClockingForUnsizedInConcat(
    const ModuleItem* item) {
  WalkEventsForUnsizedInConcat(item->clocking_event);
  WalkExprForUnsizedInConcat(item->default_input_skew_delay);
  WalkExprForUnsizedInConcat(item->default_output_skew_delay);
  for (const ClockingSignalDecl& signal : item->clocking_signals) {
    WalkExprForUnsizedInConcat(signal.skew_delay);
    WalkExprForUnsizedInConcat(signal.out_skew_delay);
    WalkExprForUnsizedInConcat(signal.hier_expr);
  }
  for (const ModuleItem* decl : item->clocking_decls)
    WalkItemForUnsizedInConcat(decl);
}

void ElaboratorOperationRules::WalkEventsForUnsizedInConcat(
    const std::vector<EventExpr>& events) {
  for (const EventExpr& event : events) {
    WalkExprForUnsizedInConcat(event.signal);
    WalkExprForUnsizedInConcat(event.iff_condition);
  }
}

void ElaboratorOperationRules::WalkCovergroupForUnsizedInConcat(
    const CovergroupDecl* group) {
  if (group == nullptr) return;
  for (const FunctionArg& formal : group->formals)
    WalkExprForUnsizedInConcat(formal.default_value);
  WalkEventsForUnsizedInConcat(group->event.clocking);
  for (const FunctionArg& formal : group->event.sample_formals)
    WalkExprForUnsizedInConcat(formal.default_value);
  for (const CoverageSpecOrOption& spec : group->items) {
    WalkExprForUnsizedInConcat(spec.option.value);
    if (spec.cover_point != nullptr)
      WalkCoverPointForUnsizedInConcat(*spec.cover_point);
    if (spec.cover_cross != nullptr)
      WalkCoverCrossForUnsizedInConcat(*spec.cover_cross);
  }
}

void ElaboratorOperationRules::WalkCoverPointForUnsizedInConcat(
    const CoverPointDecl& point) {
  WalkExprForUnsizedInConcat(point.expr);
  WalkExprForUnsizedInConcat(point.iff);
  for (const BinsOrOptions& bins : point.bins) {
    WalkExprForUnsizedInConcat(bins.option.value);
    WalkExprForUnsizedInConcat(bins.array_size);
    WalkRangesForUnsizedInConcat(bins.ranges);
    WalkExprForUnsizedInConcat(bins.with_expr);
    WalkExprForUnsizedInConcat(bins.set_expr);
    WalkExprForUnsizedInConcat(bins.iff);
    for (const TransSet& set : bins.transitions) {
      for (const TransRangeList& step : set.steps) {
        WalkRangesForUnsizedInConcat(step.items);
        WalkExprForUnsizedInConcat(step.repeat_lo);
        WalkExprForUnsizedInConcat(step.repeat_hi);
      }
    }
  }
}

void ElaboratorOperationRules::WalkCoverCrossForUnsizedInConcat(
    const CoverCrossDecl& cross) {
  WalkExprForUnsizedInConcat(cross.iff);
  for (const CrossBodyItem& body : cross.body) {
    WalkExprForUnsizedInConcat(body.option.value);
    WalkExprForUnsizedInConcat(body.bins.iff);
    WalkSelectForUnsizedInConcat(body.bins.select);
    if (body.function != nullptr)
      WalkSubroutineForUnsizedInConcat(body.function);
  }
}

void ElaboratorOperationRules::WalkSelectForUnsizedInConcat(
    const SelectExpression* select) {
  if (select == nullptr) return;
  WalkRangesForUnsizedInConcat(select->intersect);
  WalkExprForUnsizedInConcat(select->expr);
  WalkExprForUnsizedInConcat(select->matches);
  WalkSelectForUnsizedInConcat(select->lhs);
  WalkSelectForUnsizedInConcat(select->rhs);
}

void ElaboratorOperationRules::WalkRangesForUnsizedInConcat(
    const std::vector<CovergroupValueRange>& ranges) {
  for (const CovergroupValueRange& range : ranges) {
    WalkExprForUnsizedInConcat(range.lo);
    WalkExprForUnsizedInConcat(range.hi);
  }
}

void ElaboratorOperationRules::WalkSpecifyForUnsizedInConcat(
    const ModuleItem* item) {
  WalkExprForUnsizedInConcat(item->pathpulse_error);
  for (const SpecifyItem* specify : item->specify_items)
    WalkSpecifyItemForUnsizedInConcat(*specify);
}

void ElaboratorOperationRules::WalkSpecifyItemForUnsizedInConcat(
    const SpecifyItem& item) {
  const SpecifyPathDecl& path = item.path;
  const TimingCheckDecl& check = item.timing_check;
  const std::array<const std::vector<SpecifyTerminal>*, 3> kTerminalLists = {
      &path.src_ports, &path.dst_ports, &item.path_outputs};
  for (const std::vector<SpecifyTerminal>* terminals : kTerminalLists) {
    for (const SpecifyTerminal& terminal : *terminals)
      WalkTerminalForUnsizedInConcat(terminal);
  }
  WalkTerminalForUnsizedInConcat(check.ref_terminal);
  WalkTerminalForUnsizedInConcat(check.data_terminal);
  const std::array<const Expr*, 14> kExprs = {
      path.condition,         path.data_source,
      check.ref_condition,    check.data_condition,
      check.timestamp_cond,   check.timecheck_cond,
      check.delayed_ref_expr, check.delayed_data_expr,
      check.event_based_flag, check.remain_active_flag,
      item.param_packed_left, item.param_packed_right,
      item.param_value,       item.pathpulse_error};
  for (const Expr* expr : kExprs) WalkExprForUnsizedInConcat(expr);
  for (const Expr* delay : path.delays) WalkExprForUnsizedInConcat(delay);
  for (const Expr* limit : check.limits) WalkExprForUnsizedInConcat(limit);
}

void ElaboratorOperationRules::WalkTerminalForUnsizedInConcat(
    const SpecifyTerminal& terminal) {
  WalkExprForUnsizedInConcat(terminal.range_left);
  WalkExprForUnsizedInConcat(terminal.range_right);
}

void ElaboratorOperationRules::WalkGenerateBodyForUnsizedInConcat(
    const std::vector<ModuleItem*>& body) {
  if (!type_ref_mod_->instantiated_gen_bodies.contains(&body)) return;
  const std::size_t kMark = block_decls_.size();
  const std::size_t kTypedefMark = block_typedefs_.size();
  for (const ModuleItem* item : body) {
    if (item->kind == ModuleItemKind::kVarDecl)
      block_decls_.push_back(
          ConcatDeclOf(item->name, item->unpacked_dims, item->data_type));
    if (item->kind == ModuleItemKind::kTypedef) block_typedefs_.push_back(item);
  }
  for (const ModuleItem* item : body) WalkItemForUnsizedInConcat(item);
  WalkExternalConstraintsForUnsizedInConcat(&body);
  block_typedefs_.resize(kTypedefMark);
  block_decls_.resize(kMark);
}

void ElaboratorOperationRules::CheckHeaderParamsUnsizedInConcat(
    const ConcatHeaderParams& header) {
  static const std::vector<Expr*> kNoDims;
  for (std::size_t i = 0; i < header.values.size(); ++i) {
    const auto& [kName, kValue] = header.values[i];
    auto dims = header.dims.find(kName);
    CheckInitUnsizedInConcat(
        ConcatDeclOf(kName, dims == header.dims.end() ? kNoDims : dims->second,
                     header.types[i]),
        kValue);
  }
}

void ElaboratorOperationRules::CheckInitUnsizedInConcat(
    const ConcatBlockDecl& decl, const Expr* init) {
  if (init == nullptr) return;
  WalkItemsOrExprForUnsizedInConcat(
      init,
      init->kind == ExprKind::kConcatenation && DeclIsUnpackedArray(decl));
}

void ElaboratorOperationRules::CheckContAssignUnsizedInConcat(
    const ModuleItem* item) {
  WalkExprForUnsizedInConcat(item->assign_lhs);
  const Expr* rhs = item->assign_rhs;
  if (rhs->kind == ExprKind::kConcatenation &&
      IsUnpackedArrayConcatTarget(item->assign_lhs)) {
    for (auto* elem : rhs->elements) WalkExprForUnsizedInConcat(elem);
    return;
  }
  WalkExprForUnsizedInConcat(rhs);
}

void ElaboratorOperationRules::CheckVarInitUnsizedInConcat(
    const ModuleItem* item) {
  CheckInitUnsizedInConcat(
      ConcatDeclOf(item->name, item->unpacked_dims, item->data_type),
      item->init_expr);
}

}  // namespace delta
