#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/global_clocking_sampled_value.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

struct CompilationUnit;
struct RtlirModule;
struct RtlirModuleInst;
struct TypeShapeTables;

using TypeMap = std::unordered_map<std::string_view, DataTypeKind>;
using NameSet = std::unordered_set<std::string_view>;

template <typename Rule, typename Visit>
void ForEachRandsequenceRuleStmt(Rule& rule, Visit visit) {
  for (auto& sub : rule.weight_code) visit(sub);
  for (auto& prod : rule.prods) {
    for (auto& sub : prod.code_stmts) visit(sub);
  }
}

template <typename S, typename Visit>
void ForEachRandsequenceStmt(S* s, Visit visit) {
  for (auto& production : s->rs_productions) {
    for (auto& rule : production.rules) {
      ForEachRandsequenceRuleStmt(rule, visit);
    }
  }
}

template <typename Visit>
void ForEachClassBodyItem(const ClassDecl* cls, Visit visit) {
  if (cls == nullptr) return;
  for (const auto* m : cls->members) {
    if (m->kind == ClassMemberKind::kMethod) {
      visit(m->method);
    } else if (m->kind == ClassMemberKind::kClassDecl) {
      ForEachClassBodyItem(m->nested_class, visit);
    }
  }
}

template <typename Visit>
void ForEachBodyOwningItem(const std::vector<ModuleItem*>& items, Visit visit) {
  for (const auto* item : items) {
    if (item->kind == ModuleItemKind::kClassDecl) {
      ForEachClassBodyItem(item->class_decl, visit);
      continue;
    }
    visit(item);
  }
}

template <typename S, typename Visit>
void ForEachChildStmt(S* s, Visit visit) {
  for (auto& sub : s->stmts) visit(sub);
  for (auto& sub : s->fork_stmts) visit(sub);
  for (auto& sub : s->for_inits) visit(sub);
  for (auto& sub : s->for_steps) visit(sub);
  visit(s->then_branch);
  visit(s->else_branch);
  visit(s->body);
  visit(s->for_body);
  visit(s->assert_pass_stmt);
  visit(s->assert_fail_stmt);
  for (auto& ci : s->case_items) visit(ci.body);
  for (auto& rc : s->randcase_items) visit(rc.second);
  ForEachRandsequenceStmt(s, visit);
}

template <typename Visit>
void ForEachBlockLet(const Stmt* s, Visit visit) {
  if (s == nullptr) return;
  if (s->kind == StmtKind::kBlockItemDecl &&
      s->decl_item->kind == ModuleItemKind::kLetDecl)
    visit(s->decl_item);
  ForEachChildStmt(s,
                   [&visit](const Stmt* sub) { ForEachBlockLet(sub, visit); });
}

template <typename Visit>
void ForEachScopeLet(const std::vector<ModuleItem*>& items, Visit visit) {
  for (ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kLetDecl) visit(item);
  }
  ForEachBodyOwningItem(items, [&visit](const ModuleItem* owner) {
    for (const Stmt* s : owner->func_body_stmts) ForEachBlockLet(s, visit);
  });
}

template <typename Item, typename Visit>
void ForEachRandsequenceItemExpr(Item& item, Visit visit) {
  for (auto& arg : item.args) visit(arg);
}

template <typename Prod, typename Visit>
void ForEachRandsequenceProdExpr(Prod& prod, Visit visit) {
  visit(prod.condition);
  visit(prod.repeat_count);
  visit(prod.case_expr);
  ForEachRandsequenceItemExpr(prod.item, visit);
  ForEachRandsequenceItemExpr(prod.if_true, visit);
  ForEachRandsequenceItemExpr(prod.if_false, visit);
  ForEachRandsequenceItemExpr(prod.repeat_item, visit);
  for (auto& ci : prod.case_items) {
    for (auto& p : ci.patterns) visit(p);
    ForEachRandsequenceItemExpr(ci.item, visit);
  }
}

template <typename Rule, typename Visit>
void ForEachRandsequenceRuleExpr(Rule& rule, Visit visit) {
  visit(rule.weight);
  visit(rule.rand_join_expr);
  for (auto& item : rule.rand_join_items) {
    ForEachRandsequenceItemExpr(item, visit);
  }
  for (auto& prod : rule.prods) ForEachRandsequenceProdExpr(prod, visit);
}

template <typename S, typename Visit>
void ForEachRandsequenceExpr(S* s, Visit visit) {
  for (auto& production : s->rs_productions) {
    for (auto& rule : production.rules)
      ForEachRandsequenceRuleExpr(rule, visit);
  }
}

template <typename Prod, typename Visit>
void ForEachRandsequenceProdItem(Prod& prod, Visit visit) {
  visit(prod.item);
  visit(prod.if_true);
  visit(prod.if_false);
  visit(prod.repeat_item);
  for (auto& ci : prod.case_items) visit(ci.item);
}

template <typename Rule, typename Visit>
void ForEachRandsequenceRuleItem(Rule& rule, Visit visit) {
  for (auto& item : rule.rand_join_items) visit(item);
  for (auto& prod : rule.prods) ForEachRandsequenceProdItem(prod, visit);
}

template <typename S, typename Visit>
void ForEachRandsequenceItem(S* s, Visit visit) {
  for (auto& production : s->rs_productions) {
    for (auto& rule : production.rules)
      ForEachRandsequenceRuleItem(rule, visit);
  }
}

template <typename S, typename Visit>
void ForEachChildExpr(S* s, Visit visit) {
  visit(s->condition);
  visit(s->lhs);
  visit(s->rhs);
  visit(s->delay);
  visit(s->cycle_delay);
  visit(s->for_cond);
  visit(s->expr);
  visit(s->assert_expr);
  visit(s->repeat_event_count);
  visit(s->var_init);
  for (auto& ev : s->events) {
    visit(ev.signal);
    visit(ev.iff_condition);
  }
  for (auto& e : s->wait_order_events) visit(e);
  for (auto& rc : s->randcase_items) visit(rc.first);
  for (auto& ci : s->case_items) {
    for (auto& p : ci.patterns) visit(p);
  }
  for (auto& d : s->var_unpacked_dims) visit(d);
  ForEachRandsequenceExpr(s, visit);
}

template <typename Visit>
void ForEachPatternBinding(const Expr* p, Visit visit) {
  if (p == nullptr) return;
  if (p->kind == ExprKind::kBinary && p->op == TokenKind::kAmpAmpAmp) {
    ForEachPatternBinding(p->lhs, visit);
    return;
  }
  if (p->kind == ExprKind::kIdentifier && p->is_pattern_binding) {
    visit(p);
    return;
  }
  if (p->kind == ExprKind::kTagged) {
    ForEachPatternBinding(p->lhs, visit);
    return;
  }
  if (p->kind == ExprKind::kAssignmentPattern) {
    for (const Expr* e : p->elements) ForEachPatternBinding(e, visit);
  }
}

template <typename Node, typename Fn>
bool AnyExprChild(Node* e, Fn&& fn) {
  for (Node* child : {e->lhs, e->rhs, e->condition, e->true_expr, e->false_expr,
                      e->base, e->index, e->index_end, e->with_expr,
                      e->stream_range, e->repeat_count}) {
    if (fn(child)) return true;
  }
  for (Node* child : e->args) {
    if (fn(child)) return true;
  }
  for (Node* child : e->elements) {
    if (fn(child)) return true;
  }
  for (Node* child : e->pattern_keys) {
    if (fn(child)) return true;
  }
  return false;
}

template <typename Vars>
bool NamesAVariable(const Expr* e, const Vars& vars) {
  if (e == nullptr || e->kind == ExprKind::kSystemCall) return false;
  if (e->kind == ExprKind::kIdentifier) return vars.count(e->text) != 0;
  return AnyExprChild(
      e, [&](const Expr* child) { return NamesAVariable(child, vars); });
}

template <typename Node, typename Fn>
void ForEachExprChild(Node* e, Fn&& fn) {
  AnyExprChild(e, [&fn](Node* child) {
    fn(child);
    return false;
  });
}

template <typename Fn>
void ForEachExprUnder(const Expr* e, Fn& fn) {
  if (e == nullptr) return;
  fn(e);
  if (e->kind == ExprKind::kMemberAccess) {
    ForEachExprUnder(e->lhs, fn);
    return;
  }
  ForEachExprChild(e,
                   [&fn](const Expr* child) { ForEachExprUnder(child, fn); });
}

template <typename Fn>
void ForEachExprOutsideBlocks(const Stmt* s, Fn& fn) {
  if (s == nullptr || s->kind == StmtKind::kBlock || s->kind == StmtKind::kFork)
    return;
  ForEachChildExpr(s, [&fn](const Expr* e) { ForEachExprUnder(e, fn); });
  ForEachChildStmt(
      s, [&fn](const Stmt* sub) { ForEachExprOutsideBlocks(sub, fn); });
}

template <typename Fn>
void ForEachItemScopeExpr(const ModuleItem* item, Fn& fn) {
  ForEachExprUnder(item->init_expr, fn);
  ForEachExprUnder(item->assign_lhs, fn);
  ForEachExprUnder(item->assign_rhs, fn);
  if (IsProceduralItemKind(item->kind))
    ForEachExprOutsideBlocks(item->body, fn);
}

struct ProceduralRoot {
  const ModuleItem* item = nullptr;
  const Stmt* body = nullptr;
};

void CollectProceduralRoots(const std::vector<ModuleItem*>& items,
                            std::vector<ProceduralRoot>& out,
                            bool skip_defaulted = false);

bool HoldsStatementBarredFromConstantFunctions(const ModuleItem& function);

std::vector<const ModuleDecl*> EnclosingDecls(const CompilationUnit* unit,
                                              const ModuleDecl* decl);

std::optional<int64_t> ComputeDimSize(const Expr* dim,
                                      const ScopeMap& constants);

int ResolveActualArgIndex(const Expr* expr, size_t formal_index,
                          std::string_view formal_name,
                          size_t positional_count);

bool IsUnpackedStructOrUnionType(const DataType& dtype,
                                 const TypedefMap& typedefs);

std::unordered_set<std::string_view> UnpackedStructVars(
    const ModuleDecl* decl, const TypedefMap& typedefs);

struct PatternTarget {
  DataType type;
  std::vector<Expr*> dims;
  std::optional<ScopeMap> scope;
  std::optional<int64_t> first_size;
  const RtlirModule* module = nullptr;
  std::string declared_name = {};
};

struct ArrayPatternCheck {
  const TypedefMap& typedefs;
  const std::unordered_set<std::string_view>& aggregate_typedefs;
  const std::unordered_map<std::string_view, DataTypeKind>& var_types;
  PatternConstants constants;
  DiagEngine& diag;

  void Check(const Expr* pattern, const DataType& elem_type,
             const std::vector<Expr*>& dims, SourceLoc loc) const;
  void CheckSized(const Expr* pattern, const DataType& elem_type,
                  std::span<const RtlirUnpackedDim> dims, SourceLoc loc) const;
  void CheckTarget(const Expr* pattern, const PatternTarget& target,
                   SourceLoc loc) const;
};
void CheckArrayPatternIndexKeys(const ArrayPatternCheck& check,
                                const Expr* pattern, SourceLoc loc);
std::optional<std::string> ArrayPatternKeyIdentity(const Expr* key,
                                                   const ScopeMap& constants);
std::string_view LhsBaseName(const Expr* e);
const Expr* PatternReplication(const Expr* pattern);
std::optional<int64_t> PositionalItemCount(const Expr* pattern,
                                           const ScopeMap& constants);

struct StructPatternTarget {
  const TypedefMap& typedefs;
  const std::unordered_set<std::string_view>& aggregate_typedefs;
  PatternConstants constants;
  SourceLoc loc;
  DiagEngine& diag;
};
const std::vector<StructMember>* StructMembersOf(const DataType& type,
                                                 const TypedefMap& typedefs);
void CheckStructPattern(const Expr* pattern,
                        const std::vector<StructMember>& members,
                        const StructPatternTarget& target);
std::optional<int64_t> FoldPackedStructPattern(const Expr* pattern,
                                               const DataType& type,
                                               const TypedefMap& typedefs,
                                               const ScopeMap& scope);
void CheckStructPatternFor(const Expr* value, const DataType* target_type,
                           const StructPatternTarget& target);
bool CheckStructKeyValue(const Expr* value, std::string_view key,
                         const StructPatternTarget& target);
void CheckStructOrUnionPatternFor(const Expr* value,
                                  const DataType* target_type,
                                  const StructPatternTarget& target);
inline std::string_view HierRefLeftmost(const Expr* e) {
  if (e->kind == ExprKind::kIdentifier) return e->text;
  if (e->kind == ExprKind::kMemberAccess) return HierRefLeftmost(e->lhs);
  return {};
}

bool PropagatesReal(TokenKind op);

bool IsRealValued(
    const Expr* e,
    const std::unordered_map<std::string_view, DataTypeKind>& var_types);
bool ExprContainsIdent(const Expr* e, std::string_view name);
bool ExprUsesInterconnect(const Expr* e,
                          const std::unordered_set<std::string_view>& names);
bool EventsUseInterconnect(const std::vector<EventExpr>& events,
                           const std::unordered_set<std::string_view>& names);
void CollectProcTargets(const std::vector<FunctionArg>& formals,
                        const std::vector<Stmt*>& body,
                        std::unordered_map<std::string_view, SourceLoc>& out);
void CollectProcContAssignTargets(
    const std::vector<FunctionArg>& formals, const std::vector<Stmt*>& body,
    std::unordered_map<std::string_view, SourceLoc>& out);
std::span<Expr* const> PrimitiveOutputTerminals(const ModuleItem* item);
void ReportProcContAssignNets(
    const std::vector<FunctionArg>& formals, const std::vector<Stmt*>& body,
    const std::unordered_set<std::string_view>& net_names, DiagEngine& diag);

void CollectForceReleaseTargets(
    const Stmt* s, std::unordered_map<std::string_view, SourceLoc>& out);
void CheckInterconnectProcContAssign(
    const Stmt* s,
    const std::unordered_set<std::string_view>& interconnect_names,
    DiagEngine& diag);
void CheckInterconnectProceduralRead(
    const Stmt* s,
    const std::unordered_set<std::string_view>& interconnect_names,
    DiagEngine& diag);
void CheckProceduralAssignTarget(const Stmt& s, DiagEngine& diag);
void CheckProceduralAssignLhs(const Stmt* s, DiagEngine& diag);
void CheckHighzStrengthPair(const ModuleItem* item, DiagEngine& diag);
void ReportForceOverMixture(std::string_view name, SourceLoc loc,
                            DiagEngine& diag);
using SelectShapeMap = std::unordered_map<std::string_view, VarSelectShape>;

struct SelectOperands {
  const NameSet& parameters;
  const SelectShapeMap& shapes;
};

void CheckRealSelect(const Expr* e, const SelectOperands& operands,
                     DiagEngine& diag);
void CheckScalarSelect(const Expr* e, const NameSet& scalars, DiagEngine& diag);
void CheckIndexedPartSelectWidth(const Expr* e, const ScopeMap& scope,
                                 DiagEngine& diag);
void CheckScalarSelectStmt(const Stmt* s, const NameSet& scalars,
                           DiagEngine& diag);
void CheckRealSelectStmt(const Stmt* s, const SelectOperands& operands,
                         DiagEngine& diag);
void CheckIndexedPartSelectWidthStmt(const Stmt* s, const ScopeMap& scope,
                                     DiagEngine& diag);

using GclkKindPredicate = bool (*)(GlobalClockingSampledFunction);
const Expr* FindGclkFunctionRefInItem(const ModuleItem* item,
                                      GclkKindPredicate match,
                                      bool include_property_slot);

bool IsArrayQueryFunc(std::string_view callee);
bool IsArrayBuiltinMethodName(std::string_view name);

struct GivenArguments {
  std::string_view callee;
  SourceLoc loc;
  const std::vector<Expr*>& args;
  const std::vector<std::string_view>& names;

  size_t PositionalCount() const { return args.size() - names.size(); }
};
bool IsArgProvided(const GivenArguments& given, size_t i,
                   std::string_view name);
void ReportArgumentsAgainstFormals(const GivenArguments& given,
                                   const std::vector<FunctionArg>& formals,
                                   DiagEngine& diag);
void ForEachItemAndGenerateDescendant(
    const ModuleItem* item, const std::function<void(const ModuleItem*)>& fn);
bool TypedefHasDynamicDim(const std::vector<Expr*>& dims);

struct DynamicElementTables {
  const TypeShapeTables& shape;
  const CompilationUnit* unit;
};
void CheckDynamicElementsWrittenInBodies(const ModuleDecl* decl,
                                         const DynamicElementTables& tables,
                                         DiagEngine& diag);
void CheckDynamicElementsOutsideProcedures(const ModuleDecl* decl,
                                           const DynamicElementTables& tables,
                                           DiagEngine& diag);

void ReportPackageSubroutineStaticInits(const PackageDecl* pkg,
                                        DiagEngine& diag);

void CheckIsunboundedArgs(const ModuleDecl* decl, const RtlirModule* mod,
                          DiagEngine& diag);

void CheckTimeformatArgs(const ModuleDecl* decl, DiagEngine& diag);

class BodyDeclScopes {
 public:
  struct Decl {
    std::string_view name;
    const DataType* type = nullptr;
    const std::vector<Expr*>* unpacked_dims = nullptr;
    const Expr* constant = nullptr;
  };

  struct TypeDecl {
    const ModuleItem* item = nullptr;
    size_t depth = 0;
  };

  void DeclareFormal(const FunctionArg& arg);

  void DeclareVar(std::string_view name, const DataType* type,
                  const std::vector<Expr*>* unpacked_dims);

  const Decl* Find(std::string_view name) const;

  BodyDeclScopes Without(std::string_view name) const;

  const std::vector<TypeDecl>& TypeDecls() const { return type_decls_; }

  ScopeMap ConstantsWithin(const ScopeMap& outer) const;

  std::unordered_map<std::string_view, DataTypeKind> VarKindsWithin(
      const std::unordered_map<std::string_view, DataTypeKind>& outer) const;

  void Walk(const Stmt* s, const std::function<void(const Stmt*)>& visit);

 private:
  size_t depth_ = 0;
  std::vector<Decl> decls_;
  std::vector<TypeDecl> type_decls_;
};

struct TreeFrame {
  const RtlirModule* mod;
  const RtlirModuleInst* below;
};

struct TreeSite {
  const RtlirModule& mod;
  const GenBlockPrefixes& scopes;
  std::span<const TreeFrame> ancestors;
  const std::vector<RtlirModule*>& tops;
};

struct ScopeStep {
  std::string_view name;
  std::vector<int64_t> indices;
};

PatternTarget ForeignTarget(const DataType& type,
                            const std::vector<Expr*>& dims, ScopeMap scope);
std::optional<PatternTarget> InstanceItemTarget(const ModuleDecl& decl,
                                                std::string_view name);
bool AppendScopeSteps(const Expr* e, const ScopeMap& constants,
                      std::vector<ScopeStep>& steps);
std::optional<PatternTarget> ResolveSteps(std::span<const ScopeStep> steps,
                                          const TreeSite& site,
                                          const ScopeMap& unit_constants);
bool NamesVariableOf(const RtlirModule& mod, const GenBlockPrefixes& scopes,
                     std::string_view name);

struct SwitchPlace {
  const TreeSite& site;
  const ScopeMap& constants;
  const ScopeMap& unit_constants;
};

void CheckSwitchTerminals(const ModuleItem& item, const SwitchPlace& at,
                          DiagEngine& diag);

struct PatternTargetScope {
  const BodyDeclScopes& decls;
  const ScopeMap& constants;
  const ModuleDecl* module;
  const TreeSite* tree;
  const ClassDecl* cls;
  const CompilationUnit* unit;
  const TypedefMap& typedefs;
  const std::unordered_set<std::string_view>& class_names;
  const ScopeMap& unit_constants;
};

struct PatternBodyRules {
  const TypedefMap& typedefs;
  const std::unordered_map<std::string_view, std::vector<Expr*>>& td_array_dims;
  const std::unordered_set<std::string_view>& aggregate_typedefs;
  const std::unordered_map<std::string_view, DataTypeKind>& var_types;
  DiagEngine& diag;
};

struct PatternBodyPlace {
  const BodyDeclScopes* outer;
  const ScopeMap* constants;
  const ModuleDecl* module;
  const TreeSite* tree;
  const ClassDecl* cls;
  const CompilationUnit* unit;
  const std::unordered_set<std::string_view>* class_names;
  const ScopeMap* unit_constants;
};

struct PatternBody {
  const std::vector<FunctionArg>& formals;
  const std::vector<Stmt*>& stmts;
};

struct PatternSite {
  const std::vector<ModuleItem*>& items;
  const std::vector<ClassDecl*>* classes;
};

std::optional<PatternTarget> PatternTargetOf(
    const Expr* lhs, const PatternTargetScope& scope,
    const std::unordered_map<std::string_view, std::vector<Expr*>>&
        td_array_dims);

void DeclareScopeVariables(const std::vector<ModuleItem*>& items,
                           BodyDeclScopes& decls);

void CheckAssignedPattern(const Expr* lhs, const Expr* value,
                          const PatternTargetScope& scope,
                          const PatternBodyRules& rules);

void CheckBodyPatterns(const PatternBody& body, const PatternBodyPlace& place,
                       const PatternBodyRules& rules);

void CheckClassBodyPatterns(const ClassDecl& cls, const PatternBodyPlace& place,
                            const PatternBodyRules& rules);

const ClassDecl* ClassAtSite(std::string_view name, const PatternSite& site);

struct TreePatternContext {
  const CompilationUnit* unit;
  const ScopeMap& unit_constants;
  const std::unordered_set<std::string_view>& class_names;
  const PatternBodyRules& rules;
};

struct ClassBodyPlace {
  BodyDeclScopes decls;
  ScopeMap constants;
};

ClassBodyPlace OpenClassBody(const ClassDecl& cls, const BodyDeclScopes& outer,
                             const ScopeMap& constants,
                             const CompilationUnit* unit);

void CheckElaboratedTree(const std::vector<RtlirModule*>& tops,
                         const TreePatternContext& ctx);

void CheckScopeItemPatterns(const ModuleItem& item, const PatternSite& site,
                            const PatternBodyPlace& place,
                            const PatternBodyRules& rules);

std::string UnitQualifiedName(const Expr& name);

std::string CallName(const Expr* call);

std::string EnabledSubroutineName(const Stmt* s);

void ReportNonEventOperands(const ModuleDecl* decl, const TypeMap& kinds,
                            DiagEngine& diag);

bool ReturnsAValue(const ModuleItem* subroutine);

void WarnDiscardedReturn(SourceLoc loc, std::string_view callee,
                         std::string_view remedy, DiagEngine& diag);

void ValidateGenerateValueParams(const ModuleItem* item, const RtlirModule* mod,
                                 const ScopeMap& scope, DiagEngine& diag,
                                 Arena& arena);

void ValidateUnitClassCallArgs(const CompilationUnit& unit, DiagEngine& diag);

}  // namespace delta
