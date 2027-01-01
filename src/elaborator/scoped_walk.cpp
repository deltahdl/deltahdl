#include "elaborator/scoped_walk.h"

#include <cstddef>
#include <initializer_list>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/assertion_walk.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/value_scopes.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "parser/member_type.h"

namespace delta {

namespace {

const std::vector<Expr*> kNoDims;

DataType TypeOfRanges(const std::vector<std::pair<Expr*, Expr*>>& ranges) {
  DataType type;
  if (ranges.empty()) return type;
  type.packed_dim_left = ranges.front().first;
  type.packed_dim_right = ranges.front().second;
  type.extra_packed_dims.assign(ranges.begin() + 1, ranges.end());
  return type;
}

std::unordered_set<std::string_view> BoundBeside(const Expr& filtered) {
  std::unordered_set<std::string_view> bound = MatchesBindingsOf(filtered.lhs);
  ForEachPatternBinding(filtered.lhs, [&bound](const Expr* binding) {
    bound.insert(binding->text);
  });
  return bound;
}

void MarkAutomatic(const std::vector<FunctionArg>& formals, NameScope& body) {
  const bool kIsAutomatic = IsAutomaticBody(body);
  for (auto& [kName, symbol] : body.names) symbol.is_automatic = kIsAutomatic;
  for (const FunctionArg& formal : formals) {
    if (formal.is_ref_static) body.names[formal.name].is_automatic = false;
  }
}

void DeclareLabels(const Stmt* stmt, NameScope& scope) {
  if (stmt == nullptr) return;
  if (!stmt->label.empty()) scope.names.try_emplace(stmt->label);
  if (stmt->kind == StmtKind::kBlock || stmt->kind == StmtKind::kFork) return;
  ForEachChildStmt(stmt,
                   [&scope](const Stmt* sub) { DeclareLabels(sub, scope); });
}

}  // namespace

void ScopedWalk::WalkPackage(const PackageDecl& package) {
  WalkItems(package.items, scopes_.PackageScope(package.name));
}

void ScopedWalk::WalkUnit(const CompilationUnit& unit) {
  for (const PackageDecl* package : unit.packages) WalkPackage(*package);
  WalkItems(unit.cu_items, scopes_.Unit());
  for (const ClassDecl* cls : unit.classes)
    WalkDeclaredClass(*cls, scopes_.Unit());
  for (const auto* decls :
       {&unit.modules, &unit.interfaces, &unit.programs, &unit.checkers}) {
    for (const ModuleDecl* decl : *decls)
      WalkModule(*decl, scopes_.ModuleScope(*decl));
  }
  for (const BindDirective* bind : unit.bind_directives) WalkBind(*bind);
}

void ScopedWalk::WalkExprs(const std::vector<Expr*>& exprs,
                           const NameScope& scope) {
  for (const Expr* e : exprs) WalkExpr(e, scope);
}

void ScopedWalk::WalkEach(std::initializer_list<const Expr*> exprs,
                          const NameScope& scope) {
  for (const Expr* e : exprs) WalkExpr(e, scope);
}

void ScopedWalk::VisitRanges(const std::vector<Expr*>& bounds,
                             const NameScope& scope) {
  for (const Expr* bound : bounds) {
    if (bound != nullptr) VisitRange(*bound, scope);
  }
}

void ScopedWalk::VisitDims(const std::vector<Expr*>& dims,
                           const NameScope& scope) {
  VisitRanges(dims, scope);
  for (const Expr* dim : dims) {
    if (dim != nullptr) VisitUnpackedDim(*dim, scope);
  }
}

void ScopedWalk::WalkDims(const std::vector<Expr*>& dims,
                          const NameScope& scope) {
  VisitDims(dims, scope);
  WalkExprs(dims, scope);
}

void ScopedWalk::WalkParamPorts(
    const std::unordered_map<std::string_view, std::vector<Expr*>>& dims,
    const NameScope& scope) {
  for (const auto& [kName, kBounds] : dims) WalkDims(kBounds, scope);
}

void ScopedWalk::WalkWith(const Expr& call, const NameScope& scope) {
  NameScope& with = scopes_.OpenLocals(scope);
  scopes_.DeclareIterator(call, scope, with);
  WalkExpr(call.with_expr, with);
}

void ScopedWalk::WalkInlineConstraint(const Expr& call,
                                      const NameScope& scope) {
  NameScope& object = scopes_.OpenLocals(scope);
  if (call.lhs->kind == ExprKind::kMemberAccess &&
      !call.lhs->is_scope_resolution) {
    const ScopedValue kObject = scopes_.ValueOf(*call.lhs->lhs, scope);
    object.cls = kObject.cls;
    if (kObject.cls != nullptr) object.members = &scopes_.MembersOf(kObject);
    if (call.with_has_parens) object.listed = &call.with_restrict_ids;
  }
  VisitConstraints(*call.inline_constraint, object);
  WalkConstraints(call.inline_constraint->constraint_items, object);
}

const NameScope* ScopedWalk::OpenBindings(
    const std::unordered_set<std::string_view>& bound, const NameScope* outer) {
  if (bound.empty()) return outer;
  NameScope& locals = scopes_.OpenLocals(*outer);
  for (const std::string_view kName : bound) DeclareOther(kName, locals);
  return &scopes_.KeepLocals(locals);
}

const NameScope* ScopedWalk::ScopeOfOperand(const Expr& whole,
                                            const Expr* operand,
                                            const NameScope* scope) {
  if (whole.kind == ExprKind::kTernary && operand == whole.true_expr) {
    return OpenBindings(MatchesBindingsOf(whole.condition), scope);
  }
  if (whole.kind == ExprKind::kBinary && whole.op == TokenKind::kAmpAmpAmp &&
      operand == whole.rhs) {
    return OpenBindings(BoundBeside(whole), scope);
  }
  return scope;
}

void ScopedWalk::WalkExpr(const Expr* e, const NameScope& scope) {
  if (e == nullptr) return;
  VisitExpr(*e, scope);
  ReachSpecialization(*e, scope);
  if (e->type_value != nullptr) {
    WalkType(*e->type_value, e->range.start, scope);
  }
  WalkAttributes(e->attrs, scope);
  if (e->with_expr != nullptr) WalkWith(*e, scope);
  if (e->inline_constraint != nullptr) WalkInlineConstraint(*e, scope);
  WalkTree(e->property_actual, scope);
  ForEachExprChild(e, [&](const Expr* child) {
    if (child != e->with_expr) {
      WalkExpr(child, *ScopeOfOperand(*e, child, &scope));
    }
  });
}

void ScopedWalk::WalkAttributes(const std::vector<Attribute>& attrs,
                                const NameScope& scope) {
  for (const Attribute& attr : attrs) WalkExpr(attr.value, scope);
}

void ScopedWalk::WalkDist(const std::vector<ConstraintDistItem>& items,
                          const NameScope& scope) {
  for (const ConstraintDistItem& item : items) {
    WalkEach({item.value, item.lo, item.hi, item.tolerance, item.weight},
             scope);
  }
}

void ScopedWalk::WalkConstraints(const std::vector<ConstraintItem*>& items,
                                 const NameScope& scope) {
  for (const ConstraintItem* item : items) {
    NameScope& locals = scopes_.OpenLocals(scope);
    for (const std::string_view kVar : item->loop_vars) {
      DeclareOther(kVar, locals);
    }
    const NameScope& loop = scopes_.KeepLocals(locals);
    WalkExpr(item->expr, scope);
    WalkDist(item->dist, loop);
    WalkExprs(item->exprs, loop);
    WalkExprs(item->after, loop);
    WalkConstraints(item->body, loop);
    WalkConstraints(item->else_body, loop);
  }
}

void ScopedWalk::WalkEvents(const std::vector<EventExpr>& events,
                            const NameScope& scope) {
  for (const EventExpr& event : events) {
    WalkEach({event.signal, event.iff_condition}, scope);
  }
}

void ScopedWalk::WalkDelay(const SeqCycleDelay& delay, const NameScope& scope) {
  WalkExpr(delay.min_expr, scope);
  if (delay.max_expr != delay.min_expr) WalkExpr(delay.max_expr, scope);
}

void ScopedWalk::WalkTargets(const std::vector<SeqMatchAssign>& items,
                             const NameScope& scope) {
  for (const SeqMatchAssign& item : items) {
    WalkExpr(item.target, scope);
    if (item.call != nullptr) VisitMatchCall(*item.call);
  }
}

void ScopedWalk::WalkLocals(const std::vector<SeqLocalDecl>& locals,
                            SourceLoc loc, NameScope& scope) {
  for (const SeqLocalDecl& local : locals) {
    DeclareOther(local.name, scope);
    WalkDeclaredType(local.named_type, loc, scope);
    WalkDeclaredType(TypeOfRanges(local.packed_dims), loc, scope);
    WalkExpr(local.init, scope);
  }
}

void ScopedWalk::WalkSequence(const SeqLinearBody& body,
                              const NameScope& scope) {
  ForEachBody(body, [&](const SeqLinearBody& nested) {
    for (const auto& clock : nested.clocks) WalkEvents(clock, scope);
    WalkEvents(nested.clock_out, scope);
    for (const SeqCycleDelay& delay : nested.delays) WalkDelay(delay, scope);
    for (const SeqRepetition& count : nested.repetitions) {
      WalkDelay(count, scope);
    }
    for (const auto& items : nested.match_items) WalkTargets(items, scope);
    WalkTargets(nested.first_match_items, scope);
  });
  ForEachBodyExpr(body, [&](const Expr* e) { WalkExpr(e, scope); });
}

void ScopedWalk::WalkTree(const PropertyExprNode* tree,
                          const NameScope& scope) {
  ForEachTreeNode(tree, [&](const PropertyExprNode& node) {
    WalkEach({node.boolean, node.range_min}, scope);
    if (node.range_max != node.range_min) WalkExpr(node.range_max, scope);
    WalkEvents(node.clock, scope);
    for (const auto& values : node.case_values) WalkExprs(values, scope);
    if (node.sequence == nullptr) return;
    WalkEvents(node.sequence->seq_clock, scope);
    WalkSequence(node.sequence->seq_linear, scope);
  });
}

void ScopedWalk::WalkTypes(const std::vector<DataType>& types, SourceLoc loc,
                           const NameScope& scope) {
  for (const DataType& type : types) WalkType(type, loc, scope);
}

void ScopedWalk::WalkType(const DataType& type, SourceLoc loc,
                          const NameScope& scope) {
  VisitType(type, loc, scope);
  ReachSpecialization(type, scope);
  WalkExpr(type.type_ref_expr, scope);
  WalkEach({type.packed_dim_left, type.packed_dim_right}, scope);
  for (const auto& [kLeft, kRight] : type.extra_packed_dims) {
    WalkEach({kLeft, kRight}, scope);
  }
  for (const DataType& specialized : type.specialized_scopes) {
    WalkTypes(specialized.type_params, loc, scope);
  }
  WalkTypes(type.type_params, loc, scope);
  for (const StructMember& member : type.struct_members) {
    WalkType(TypeOfMember(member), loc, scope);
    WalkExprs(member.unpacked_dims, scope);
    WalkExpr(member.init_expr, scope);
    WalkAttributes(member.attrs, scope);
  }
}

void ScopedWalk::VisitTypeRanges(const DataType& type, const NameScope& scope) {
  VisitRanges({type.packed_dim_left, type.packed_dim_right}, scope);
  for (const auto& [kLeft, kRight] : type.extra_packed_dims) {
    VisitRanges({kLeft, kRight}, scope);
  }
  for (const DataType& specialized : type.specialized_scopes) {
    VisitTypeRanges(specialized, scope);
  }
  for (const DataType& param : type.type_params) VisitTypeRanges(param, scope);
  for (const StructMember& member : type.struct_members) {
    VisitTypeRanges(TypeOfMember(member), scope);
    VisitDims(member.unpacked_dims, scope);
  }
}

void ScopedWalk::WalkDeclaredType(const DataType& type, SourceLoc loc,
                                  const NameScope& scope) {
  VisitTypeRanges(type, scope);
  WalkType(type, loc, scope);
}

SourceLoc ScopedWalk::UsedAt(const Expr& e) const {
  return declared_at_ == nullptr ? e.range.start : *declared_at_;
}

void ScopedWalk::WalkDeclaredTypes(const std::vector<DataType>& types,
                                   SourceLoc loc, const NameScope& scope) {
  for (const DataType& type : types) WalkDeclaredType(type, loc, scope);
}

void ScopedWalk::WalkParamTypes(const std::vector<DataType>& types,
                                const std::vector<SourceLoc>& locs,
                                const NameScope& scope) {
  for (std::size_t i = 0; i < types.size(); ++i) {
    declared_at_ = &locs[i];
    WalkDeclaredType(types[i], locs[i], scope);
  }
  declared_at_ = nullptr;
}

void ScopedWalk::DeclareLoopNames(const Stmt& stmt, NameScope& scope) {
  for (const std::string_view kVar : stmt.foreach_vars) {
    DeclareOther(kVar, scope);
    scope.names[kVar].is_variable = true;
  }
  for (std::size_t i = 0; i < stmt.for_init_types.size(); ++i) {
    if (stmt.for_init_types[i].kind == DataTypeKind::kImplicit) continue;
    DeclareData(stmt.for_inits[i]->lhs->text, stmt.for_init_types[i], kNoDims,
                scope);
    ValueSymbol& variable = scope.names[stmt.for_inits[i]->lhs->text];
    variable.is_variable = true;
    variable.is_automatic = true;
  }
}

void ScopedWalk::WalkRandsequence(const Stmt& stmt, const NameScope& outer) {
  std::unordered_set<std::string_view> values;
  for (const RsProduction& production : stmt.rs_productions) {
    if (production.has_return_type &&
        production.return_type.kind != DataTypeKind::kVoid) {
      values.insert(production.name);
    }
  }
  for (const RsProduction& production : stmt.rs_productions) {
    WalkDeclaredType(production.return_type, stmt.range.start, outer);
    WalkFormals(production.ports, stmt.range.start, outer);
    for (const RsRule& rule : production.rules) {
      NameScope& locals = scopes_.OpenLocals(outer);
      ForEachRandsequenceRuleItem(rule, [&](const RsProductionItem& item) {
        if (values.contains(item.name)) DeclareOther(item.name, locals);
      });
      DeclareFormals(production.ports, locals);
      const NameScope& scope = scopes_.KeepLocals(locals);
      ForEachRandsequenceRuleExpr(rule,
                                  [&](const Expr* e) { WalkExpr(e, scope); });
      WalkCodeBlock(rule.weight_code, scope);
      for (const RsProd& prod : rule.prods)
        WalkCodeBlock(prod.code_stmts, scope);
    }
  }
}

void ScopedWalk::WalkCodeBlock(const std::vector<Stmt*>& stmts,
                               const NameScope& outer) {
  NameScope& locals = scopes_.OpenLocals(outer);
  scopes_.DeclareStmts(stmts, locals);
  for (const Stmt* stmt : stmts) DeclareLabels(stmt, locals);
  const NameScope& scope = scopes_.KeepLocals(locals);
  for (const Stmt* stmt : stmts) WalkStmt(stmt, scope);
}

void ScopedWalk::WalkStmt(const Stmt* stmt, const NameScope& outer) {
  if (stmt == nullptr) return;
  NameScope& locals = scopes_.OpenBlock(*stmt, outer);
  scopes_.DeclareStmts(stmt->stmts, locals);
  scopes_.DeclareStmts(stmt->fork_stmts, locals);
  DeclareLoopNames(*stmt, locals);
  if (!stmt->label.empty()) locals.names.try_emplace(stmt->label);
  for (const Stmt* sub : stmt->stmts) DeclareLabels(sub, locals);
  for (const Stmt* sub : stmt->fork_stmts) DeclareLabels(sub, locals);
  const NameScope& scope = scopes_.KeepLocals(locals);
  if (stmt->kind == StmtKind::kVarDecl) {
    if (stmt->var_is_param) VisitItem(*stmt->decl_item, scope);
    WalkDeclaredType(stmt->var_decl_type, stmt->range.start, scope);
    VisitDims(stmt->var_unpacked_dims, scope);
  }
  WalkDeclaredTypes(stmt->for_init_types, stmt->range.start, scope);
  WalkAttributes(stmt->attrs, scope);
  VisitStmt(*stmt, scope);
  if (stmt->kind == StmtKind::kRandsequence) {
    WalkRandsequence(*stmt, scope);
    return;
  }
  ForEachChildExpr(stmt, [&](const Expr* e) { WalkExpr(e, scope); });
  WalkExpr(stmt->assert_disable_iff, scope);
  WalkEvents(stmt->assert_clock, scope);
  WalkTree(stmt->assert_property, scope);
  if (stmt->assert_sequence != nullptr) {
    WalkSequence(stmt->assert_sequence->seq_linear, scope);
  }
  if (stmt->decl_item != nullptr) WalkItem(*stmt->decl_item, scope);
  ForEachChildStmtWithBindings(
      stmt,
      [&](const Stmt* sub, const std::unordered_set<std::string_view>& bound) {
        WalkStmt(sub, *OpenBindings(bound, &scope));
      });
}

void ScopedWalk::WalkFormals(const std::vector<FunctionArg>& formals,
                             SourceLoc loc, const NameScope& scope) {
  for (const FunctionArg& formal : formals) {
    WalkDeclaredType(formal.data_type, loc, scope);
    WalkExpr(formal.default_value, scope);
    WalkDims(formal.unpacked_dims, scope);
  }
}

void ScopedWalk::WalkBody(const ModuleItem& item, const NameScope& outer) {
  WalkDeclaredType(item.return_type, item.loc, outer);
  WalkFormals(item.func_args, item.loc, outer);
  NameScope& locals = scopes_.OpenSubroutine(item, outer);
  DeclareResult(item, locals);
  DeclareFormals(item.func_args, locals);
  MarkAutomatic(item.func_args, locals);
  if (item.kind == ModuleItemKind::kLetDecl) {
    for (auto& [kName, symbol] : locals.names) symbol.is_variable = false;
  }
  scopes_.DeclareStmts(item.func_body_stmts, locals);
  for (const Stmt* stmt : item.func_body_stmts) DeclareLabels(stmt, locals);
  const NameScope& scope = scopes_.KeepLocals(locals);
  for (const Stmt* stmt : item.func_body_stmts) WalkStmt(stmt, scope);
  if (item.kind == ModuleItemKind::kLetDecl) WalkExpr(item.init_expr, scope);
}

void ScopedWalk::WalkSubroutine(const ModuleItem& item,
                                const NameScope& scope) {
  const ClassDecl* cls = item.method_class.empty()
                             ? nullptr
                             : scopes_.ClassNamed(item.method_class, scope);
  const NameScope* within =
      cls == nullptr ? &scope : scopes_.ClassDeclaredIn(*cls, scope);
  if (within != nullptr) WalkBody(item, *within);
}

void ScopedWalk::WalkPropertyOrSequence(const ModuleItem& item,
                                        const NameScope& outer) {
  NameScope& scope = scopes_.OpenLocals(outer);
  for (std::size_t i = 0; i < item.prop_formals.size(); ++i) {
    if (item.prop_formal_types[i] != nullptr) {
      DeclareData(item.prop_formals[i], *item.prop_formal_types[i],
                  item.prop_formal_unpacked_dims[i], scope);
    } else {
      DeclareOther(item.prop_formals[i], scope);
    }
  }
  for (const DataType* type : item.prop_formal_types) {
    if (type != nullptr) WalkDeclaredType(*type, item.loc, outer);
  }
  WalkLocals(item.prop_locals, item.loc, scope);
  WalkLocals(item.seq_linear.locals, item.loc, scope);
  for (const auto& dims : item.prop_formal_unpacked_dims) {
    WalkDims(dims, outer);
  }
  WalkExprs(item.prop_formal_defaults, outer);
  WalkEvents(item.prop_clock, scope);
  WalkEvents(item.seq_clock, scope);
  WalkEach({item.prop_body_expr, item.prop_disable_iff}, scope);
  WalkTree(item.prop_body_tree, scope);
  WalkSequence(item.seq_linear, scope);
}

void ScopedWalk::WalkValueRanges(
    const std::vector<CovergroupValueRange>& ranges, const NameScope& scope) {
  for (const CovergroupValueRange& range : ranges) {
    WalkEach({range.lo, range.hi}, scope);
  }
}

void ScopedWalk::WalkBins(const BinsOrOptions& bins, const NameScope& scope) {
  WalkEach({bins.option.value, bins.array_size, bins.set_expr, bins.iff},
           scope);
  NameScope& with = scopes_.OpenLocals(scope);
  DeclareOther("item", with);
  WalkExpr(bins.with_expr, with);
  WalkValueRanges(bins.ranges, scope);
  for (const TransSet& set : bins.transitions) {
    for (const TransRangeList& step : set.steps) {
      WalkValueRanges(step.items, scope);
      WalkEach({step.repeat_lo, step.repeat_hi}, scope);
    }
  }
}

void ScopedWalk::WalkBinsSelection(const SelectExpression* select,
                                   const NameScope& scope) {
  if (select == nullptr) return;
  WalkValueRanges(select->intersect, scope);
  WalkEach({select->expr, select->matches}, scope);
  WalkBinsSelection(select->lhs, scope);
  WalkBinsSelection(select->rhs, scope);
}

void ScopedWalk::WalkCross(const CoverCrossDecl& cross,
                           const NameScope& scope) {
  WalkExpr(cross.iff, scope);
  NameScope& crossed = scopes_.OpenLocals(scope);
  for (const CrossItem& item : cross.items) DeclareOther(item.name, crossed);
  for (const CrossBodyItem& item : cross.body) {
    if (item.function != nullptr) WalkBody(*item.function, scope);
    WalkEach({item.option.value, item.bins.iff}, scope);
    WalkBinsSelection(item.bins.select, crossed);
  }
}

void ScopedWalk::WalkCovergroup(const CovergroupDecl& group, SourceLoc loc,
                                const NameScope& outer) {
  WalkFormals(group.formals, loc, outer);
  WalkFormals(group.event.sample_formals, loc, outer);
  NameScope& scope = scopes_.OpenLocals(outer);
  DeclareFormals(group.formals, scope);
  DeclareFormals(group.event.sample_formals, scope);
  VisitCovergroup(group, loc, scope);
  WalkEvents(group.event.clocking, scope);
  for (const CoverageSpecOrOption& item : group.items) {
    WalkExpr(item.option.value, scope);
    if (item.cover_point != nullptr) {
      WalkEach({item.cover_point->expr, item.cover_point->iff}, scope);
      for (const BinsOrOptions& bins : item.cover_point->bins) {
        WalkBins(bins, scope);
      }
    }
    if (item.cover_cross != nullptr) WalkCross(*item.cover_cross, scope);
  }
}

void ScopedWalk::WalkHeader(const ClassDecl& cls, const NameScope& scope) {
  VisitClass(cls, scope);
  ReachBaseClass(cls, scope);
  WalkDeclaredTypes(cls.base_class_type_params, cls.range.start, scope);
  for (const auto* refs : {&cls.extends_interfaces, &cls.implements_types}) {
    for (const InterfaceRef& ref : *refs) {
      WalkDeclaredTypes(ref.type_params, cls.range.start, scope);
    }
  }
  if (!scope.is_bound)
    WalkParamTypes(cls.param_types, cls.param_port_locs, scope);
  WalkParamPorts(cls.param_port_unpacked_dims, scope);
  for (const auto& [kName, kValue] : cls.params) WalkExpr(kValue, scope);
  WalkExprs(cls.extends_args, scope);
}

void ScopedWalk::WalkDeclaredClass(const ClassDecl& cls,
                                   const NameScope& outer) {
  const NameScope* scope = scopes_.ClassDeclaredIn(cls, outer);
  if (scope != nullptr) WalkClass(cls, *scope);
}

void ScopedWalk::WalkClass(const ClassDecl& cls, const NameScope& scope) {
  WalkHeader(cls, scope);
  for (const ClassMember* member : cls.members) {
    WalkAttributes(member->attrs, scope);
    WalkDeclaredType(member->data_type, member->loc, scope);
    if (member->typedef_item != nullptr) WalkItem(*member->typedef_item, scope);
    WalkDims(member->unpacked_dims, scope);
    WalkExpr(member->init_expr, scope);
    VisitConstraints(*member, scope);
    WalkConstraints(member->constraint_items, scope);
    if (member->method != nullptr) WalkBody(*member->method, scope);
    if (member->nested_class != nullptr)
      WalkDeclaredClass(*member->nested_class, scope);
    if (member->covergroup != nullptr) {
      WalkCovergroup(*member->covergroup, member->loc, scope);
    }
  }
}

void ScopedWalk::WalkGenerate(const ModuleItem& item, const NameScope& outer) {
  WalkExpr(item.gen_cond, outer);
  for (const GenerateCaseItem& arm : item.gen_case_items) {
    WalkExprs(arm.patterns, outer);
    WalkGenerateBlock(arm.body, {}, outer);
  }
  WalkGenerateBlock(
      item.gen_body,
      item.gen_init == nullptr ? std::string_view() : item.gen_init->lhs->text,
      outer);
  if (item.gen_else != nullptr) WalkGenerate(*item.gen_else, outer);
}

void ScopedWalk::WalkGenerateBlock(const std::vector<ModuleItem*>& items,
                                   std::string_view index,
                                   const NameScope& outer) {
  if (items.empty() || !IsBuilt(items)) return;
  WalkItems(items, scopes_.OpenGenerateBlock(items, index, outer));
}

void ScopedWalk::WalkInstance(const ModuleItem& item, const NameScope& scope) {
  VisitInstance(item, scope);
  for (const auto& [kName, kValue] : item.inst_params) WalkExpr(kValue, scope);
  for (const auto& [kName, kValue] : item.inst_ports) WalkExpr(kValue, scope);
  for (const auto& [kLeft, kRight] : item.inst_dims) {
    WalkEach({kLeft, kRight}, scope);
  }
  for (const auto& [kTarget, kValue] : item.defparam_assigns) {
    WalkExpr(kValue, scope);
  }
  WalkExprs(item.gate_terminals, scope);
}

void ScopedWalk::WalkBind(const BindDirective& bind) {
  const NameScope* target = scopes_.ModuleNamed(bind.target.path);
  if (target != nullptr) {
    WalkInstance(*bind.instantiation, *target);
  }
}

void ScopedWalk::WalkClocking(const ModuleItem& item, const NameScope& scope) {
  WalkEvents(item.clocking_event, scope);
  WalkEach({item.default_input_skew_delay, item.default_output_skew_delay},
           scope);
  for (const ClockingSignalDecl& signal : item.clocking_signals) {
    WalkEach({signal.hier_expr, signal.skew_delay, signal.out_skew_delay},
             scope);
  }
}

void ScopedWalk::WalkTerminals(const std::vector<SpecifyTerminal>& terminals,
                               const NameScope& scope) {
  for (const SpecifyTerminal& terminal : terminals) {
    WalkEach({terminal.range_left, terminal.range_right}, scope);
  }
}

void ScopedWalk::WalkSpecify(const SpecifyItem& item, const NameScope& scope) {
  const SpecifyPathDecl& path = item.path;
  WalkTerminals(path.src_ports, scope);
  WalkTerminals(path.dst_ports, scope);
  WalkTerminals(item.path_outputs, scope);
  WalkEach({path.condition, path.data_source}, scope);
  WalkExprs(path.delays, scope);
  const TimingCheckDecl& check = item.timing_check;
  WalkTerminals({check.ref_terminal, check.data_terminal}, scope);
  WalkEach(
      {check.ref_condition, check.data_condition, check.timestamp_cond,
       check.timecheck_cond, check.delayed_ref_expr, check.delayed_data_expr,
       check.event_based_flag, check.remain_active_flag},
      scope);
  WalkExprs(check.limits, scope);
  WalkDeclaredType(
      TypeOfRanges({{item.param_packed_left, item.param_packed_right}}),
      item.loc, scope);
  WalkEach({item.param_value, item.pathpulse_reject, item.pathpulse_error},
           scope);
}

static bool DeclaresAType(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kTypedef ||
         (item.kind == ModuleItemKind::kParamDecl &&
          item.data_type.kind == DataTypeKind::kVoid);
}

void ScopedWalk::WalkItem(const ModuleItem& item, const NameScope& scope) {
  VisitItem(item, scope);
  if (DeclaresAType(item)) declared_at_ = &item.loc;
  WalkAttributes(item.attrs, scope);
  WalkDeclaredType(item.data_type, item.loc, scope);
  WalkDeclaredType(item.typedef_type, item.loc, scope);
  WalkDims(item.unpacked_dims, scope);
  declared_at_ = nullptr;
  WalkEach({item.assign_lhs, item.assign_rhs, item.assign_delay,
            item.assign_delay_fall, item.assign_delay_decay, item.net_delay,
            item.net_delay_fall, item.net_delay_decay, item.gate_delay,
            item.gate_delay_fall, item.gate_delay_decay, item.assert_expr},
           scope);
  if (item.kind != ModuleItemKind::kLetDecl) WalkExpr(item.init_expr, scope);
  WalkExprs(item.alias_nets, scope);
  WalkInstance(item, scope);
  WalkStmt(item.body, scope);
  if (item.body == nullptr) {
    WalkStmt(item.assert_pass_stmt, scope);
    WalkStmt(item.assert_fail_stmt, scope);
  }
  WalkEvents(item.sensitivity, scope);
  WalkSubroutine(item, scope);
  WalkPropertyOrSequence(item, scope);
  WalkClocking(item, scope);
  WalkGenerate(item, scope);
  for (const SpecifyItem* specify : item.specify_items) {
    WalkSpecify(*specify, scope);
  }
  if (item.class_decl != nullptr) WalkDeclaredClass(*item.class_decl, scope);
  if (item.covergroup != nullptr)
    WalkCovergroup(*item.covergroup, item.loc, scope);
  if (item.nested_module_decl != nullptr && !scopes_.BindsTypeParameters()) {
    WalkModule(*item.nested_module_decl,
               scopes_.ModuleScope(*item.nested_module_decl));
  }
}

void ScopedWalk::WalkItems(const std::vector<ModuleItem*>& items,
                           const NameScope& scope) {
  for (const ModuleItem* item : items) {
    if (instance_sites_ != nullptr && item->kind == ModuleItemKind::kModuleInst)
      instance_sites_->emplace(item, &scope);
    WalkItem(*item, scope);
  }
}

void ScopedWalk::WalkModule(const ModuleDecl& decl, const NameScope& scope) {
  VisitModule(decl, scope);
  if (!scope.is_bound)
    WalkParamTypes(decl.param_types, decl.param_port_locs, scope);
  WalkParamPorts(decl.param_port_unpacked_dims, scope);
  for (const auto& [kName, kValue] : decl.params) WalkExpr(kValue, scope);
  for (const PortDecl& port : decl.ports) {
    WalkAttributes(port.attrs, scope);
    WalkDeclaredType(port.data_type,
                     port.declared_at.IsValid() ? port.declared_at : port.loc,
                     scope);
    WalkEach({port.default_value, port.port_expr}, scope);
    WalkDims(port.unpacked_dims, scope);
  }
  for (const ModportDecl* modport : decl.modports) {
    for (const ModportPort& port : modport->ports) {
      WalkExpr(port.expr, scope);
      if (port.prototype != nullptr) WalkSubroutine(*port.prototype, scope);
    }
  }
  if (!scopes_.BindsTypeParameters()) {
    for (const BindDirective* bind : decl.bind_directives) WalkBind(*bind);
  }
  WalkItems(decl.items, scope);
}

}  // namespace delta
