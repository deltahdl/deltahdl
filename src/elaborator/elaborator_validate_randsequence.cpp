#include <algorithm>
#include <cstddef>
#include <format>
#include <functional>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/covergroup_variables.h"
#include "elaborator/declared_types.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/implication_operator_rules.h"
#include "elaborator/net_data_type.h"
#include "elaborator/nettype_uses.h"
#include "elaborator/return_value_fit.h"
#include "elaborator/type_eval.h"
#include "elaborator/virtual_interface_target.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "parser/override_specifier_placement.h"

namespace delta {

namespace {

using ProductionsByName =
    std::unordered_map<std::string_view, const RsProduction*>;

ProductionsByName DeclaredProductions(const Stmt* s) {
  ProductionsByName declared;
  for (const auto& production : s->rs_productions) {
    declared.emplace(production.name, &production);
  }
  return declared;
}

void CheckProductionItem(const RsProductionItem& item,
                         const ProductionsByName& declared, DiagEngine& diag) {
  if (item.name.empty()) return;
  const auto kFound = declared.find(item.name);
  if (kFound != declared.end()) {
    ReportArgumentsAgainstFormals(
        {item.name, item.loc, item.args, item.arg_names}, kFound->second->ports,
        diag);
    return;
  }
  diag.ErrorOnce(
      item.loc,
      std::format("randsequence production item names '{}', which is "
                  "not one of the productions this randsequence "
                  "statement declares",
                  item.name),
      Subclause("18.17"));
}

void CheckReturnValue(const Stmt* s, const RsProduction& production,
                      const CheckedType& ret, const ReturnCtx& ctx,
                      DiagEngine& diag) {
  if (s->expr == nullptr) {
    diag.ErrorOnce(
        s->range.start,
        std::format("return in production '{}', which returns a value, "
                    "gives no value to return",
                    production.name),
        Subclause("18.17.7"));
    return;
  }
  if (ReturnValueFits(ret, CheckedTypeOfValue(s->expr, ctx),
                      {ctx.unit, &ctx.typedefs}))
    return;
  diag.ErrorOnce(
      s->range.start,
      std::format("return expression in production '{}' is not "
                  "assignment-compatible with the production's return "
                  "type",
                  production.name),
      Subclause("18.17.7"));
}

void CheckProductionReturns(const Stmt* s, const RsProduction& production,
                            const CheckedType& ret, const ReturnCtx& ctx,
                            DiagEngine& diag) {
  if (s == nullptr || s->kind == StmtKind::kRandsequence) return;
  if (s->kind == StmtKind::kReturn) {
    CheckReturnValue(s, production, ret, ctx, diag);
    return;
  }
  ForEachChildInScope(s, ctx, [&](const Stmt* sub, const ReturnCtx& inner) {
    CheckProductionReturns(sub, production, ret, inner, diag);
  });
}

DeclaredLocals CodeBlockLocals(const RsProduction& production,
                               const std::vector<Stmt*>& block,
                               const DeclaredLocals& outer) {
  DeclaredLocals locals = outer;
  for (const auto& port : production.ports)
    locals[port.name] = {&port.data_type, &port.unpacked_dims};
  EnterDeclaredLocals(block, locals);
  return locals;
}

void CheckRandsequenceNames(const Stmt* s, const ReturnCtx& outer,
                            DiagEngine& diag);

bool ReturnsAValue(const RsProduction& production) {
  return production.has_return_type &&
         production.return_type.kind != DataTypeKind::kVoid;
}

void CheckCodeBlock(const std::vector<Stmt*>& block,
                    const RsProduction& production, const ReturnCtx& outer,
                    DiagEngine& diag) {
  const ReturnCtx kCtx{outer.typedefs, outer.unit,
                       CodeBlockLocals(production, block, outer.locals)};
  for (const Stmt* s : block) CheckRandsequenceNames(s, kCtx, diag);
  if (!ReturnsAValue(production)) return;
  const CheckedType kRet = CheckedTypeOf(production.return_type, kCtx);
  for (const Stmt* s : block)
    CheckProductionReturns(s, production, kRet, kCtx, diag);
}

void CheckRuleCodeBlocks(const RsRule& rule, const RsProduction& production,
                         const ReturnCtx& outer, DiagEngine& diag) {
  for (const RsProd& prod : rule.prods)
    CheckCodeBlock(prod.code_stmts, production, outer, diag);
  CheckCodeBlock(rule.weight_code, production, outer, diag);
}

void CheckCodeBlocks(const Stmt* s, const ReturnCtx& outer, DiagEngine& diag) {
  for (const RsProduction& production : s->rs_productions) {
    for (const RsRule& rule : production.rules)
      CheckRuleCodeBlocks(rule, production, outer, diag);
  }
}

void CheckTopProduction(const Stmt* s, DiagEngine& diag) {
  const std::string_view kNamed = s->rs_top_production;
  const auto kTop = std::ranges::find_if(
      s->rs_productions, [&](const RsProduction& production) {
        return kNamed.empty() || production.name == kNamed;
      });
  if (kTop != s->rs_productions.end()) {
    ReportArgumentsAgainstFormals({kTop->name, s->range.start, {}, {}},
                                  kTop->ports, diag);
    return;
  }
  if (kNamed.empty()) return;
  diag.ErrorOnce(
      s->range.start,
      std::format("randsequence names '{}' as its top-level "
                  "production, which is not one of the productions it "
                  "declares",
                  kNamed),
      Subclause("18.17"));
}

void CheckRandsequence(const Stmt* s, const ReturnCtx& outer,
                       DiagEngine& diag) {
  CheckTopProduction(s, diag);
  const ProductionsByName kDeclared = DeclaredProductions(s);
  ForEachRandsequenceItem(s, [&](const RsProductionItem& item) {
    CheckProductionItem(item, kDeclared, diag);
  });
  CheckCodeBlocks(s, outer, diag);
}

void CheckRandsequenceNames(const Stmt* s, const ReturnCtx& outer,
                            DiagEngine& diag) {
  if (!s) return;
  if (s->kind == StmtKind::kRandsequence) {
    CheckRandsequence(s, outer, diag);
    return;
  }
  ForEachChildInScope(s, outer, [&](const Stmt* sub, const ReturnCtx& inner) {
    CheckRandsequenceNames(sub, inner, diag);
  });
}

bool HoldsRandsequence(const Stmt* s) {
  if (s == nullptr) return false;
  if (s->kind == StmtKind::kRandsequence) return true;
  bool holds = false;
  ForEachChildStmt(
      s, [&](const Stmt* sub) { holds = holds || HoldsRandsequence(sub); });
  return holds;
}

bool ItemHoldsRandsequence(const ModuleItem* item) {
  return HoldsRandsequence(item->body) ||
         HoldsRandsequence(item->assert_pass_stmt) ||
         HoldsRandsequence(item->assert_fail_stmt) ||
         std::ranges::any_of(item->func_body_stmts, HoldsRandsequence);
}

void CheckItemRandsequences(const ModuleItem* item, const ReturnCtx& around,
                            DiagEngine& diag) {
  for (const Stmt* s :
       {item->body, item->assert_pass_stmt, item->assert_fail_stmt}) {
    CheckRandsequenceNames(s, around, diag);
  }
  const ReturnCtx kBody{around.typedefs, around.unit,
                        SubroutineLocals(item, around.locals)};
  for (const Stmt* s : item->func_body_stmts) {
    CheckRandsequenceNames(s, kBody, diag);
  }
}

std::function<bool(std::string_view)> UnitCovergroups(
    const CompilationUnit* unit) {
  return [unit](std::string_view name) {
    return UnitDeclaresCovergroup(unit, name);
  };
}

}  // namespace

void Elaborator::ValidateRandsequenceProductionNames(const ModuleDecl* decl) {
  CheckRandsequenceNamesIn(decl->items);
}

void Elaborator::CheckRandsequenceNamesIn(
    const std::vector<ModuleItem*>& items) {
  std::vector<const ModuleItem*> holders;
  ForEachBodyOwningItem(items, [&](const ModuleItem* item) {
    if (ItemHoldsRandsequence(item)) holders.push_back(item);
  });
  if (holders.empty()) return;
  SubroutineScopes scopes(items, typedefs_, *unit_);
  for (const ModuleItem* item : holders) {
    CheckItemRandsequences(item, scopes.Around(item), diag_);
  }
}

void Elaborator::ElaborateScopeLetFormals(
    const std::vector<ModuleItem*>& items) {
  ForEachScopeLet(
      items, [this](ModuleItem* let) { ElaborateLetFormals(let, nullptr); });
}

void Elaborator::ValidatePerDeclarationRulesInScopeItems(
    const std::vector<ModuleItem*>& items) {
  ElaborateScopeLetFormals(items);
  CheckJumpStatementsIn(items);
  CheckRandsequenceNamesIn(items);
  CheckForeachLoopsIn(items);
  CheckPatternsIn(items);
  CheckRealUsesIn(items);
  for (const ModuleItem* item : items) {
    ReportItemImplicationOperators(*item, diag_);
    if (item->kind == ModuleItemKind::kFunctionDecl ||
        item->kind == ModuleItemKind::kTaskDecl) {
      ReportMisplacedOverrideSpecifiers(*item, diag_);
    }
  }
}

void Elaborator::ValidatePerDeclarationRulesInUnitClass(const ClassDecl* cls) {
  std::vector<ModuleItem*> methods;
  ForEachClassBodyItem(cls, [&](const ModuleItem* m) {
    methods.push_back(const_cast<ModuleItem*>(m));
  });
  ElaborateScopeLetFormals(methods);
  CheckJumpStatementsIn(methods);
  CheckRandsequenceNamesIn(methods);
  CheckForeachLoopsInClass(cls);
  CheckPatternsInClass(cls);
  CheckRealUsesInClass(cls);
  ReportClassImplicationOperators(cls, diag_);
}

static std::optional<std::string_view> PackageMemberName(std::string_view key,
                                                         std::string_view pkg) {
  const std::size_t kPrefix = pkg.size() + 2;
  if (key.size() <= kPrefix || !key.starts_with(pkg) ||
      key.substr(pkg.size(), 2) != "::" ||
      key.find("::", kPrefix) != std::string_view::npos)
    return std::nullopt;
  return key.substr(kPrefix);
}

template <typename Table>
static Table PackageScoped(const Table& table, const PackageDecl& pkg) {
  Table scoped = table;
  for (const auto& entry : table) {
    if (auto name = PackageMemberName(entry.first, pkg.name))
      scoped.insert_or_assign(*name, entry.second);
  }
  return scoped;
}

static NameSet PackageScopeClassNames(const PackageDecl& pkg,
                                      const NameSet& class_names) {
  NameSet scoped = class_names;
  for (std::string_view key : class_names) {
    if (auto name = PackageMemberName(key, pkg.name)) scoped.insert(*name);
  }
  return scoped;
}

using ModuleLookup = std::function<const ModuleDecl*(std::string_view)>;

static DeclaredTypeVisit UnitDeclaredTypeCheck(
    const AggregateShapeCtx& ctx,
    const std::function<bool(std::string_view)>& names_covergroup,
    const ModuleLookup& find_module) {
  return [&ctx, &names_covergroup, &find_module](const DeclaredType& declared) {
    CheckDeclaredTypeRules(declared, ctx, names_covergroup);
    ValidateVirtualInterfaceType(declared.type, declared.loc, find_module,
                                 ctx.diag);
  };
}

void Elaborator::CheckUnitScopeDeclaredTypes() {
  const std::function<bool(std::string_view)> kCovergroups =
      UnitCovergroups(unit_);
  const ModuleLookup kFindModule = [this](std::string_view name) {
    return FindModule(name);
  };
  const TypeShapeTables kUnit{typedefs_, td_array_dims_, class_names_};
  const AggregateShapeCtx kUnitCtx{kUnit, &cu_param_scope_, diag_};
  const DeclaredTypeVisit kUnitCheck =
      UnitDeclaredTypeCheck(kUnitCtx, kCovergroups, kFindModule);
  for (const ModuleItem* item : unit_->cu_items)
    ForEachUnitItemDeclaredType(item, kUnitCheck);
  for (const auto* cls : unit_->classes)
    ForEachClassDeclaredType(cls, kUnitCheck);
  for (const PackageDecl* pkg : unit_->packages) {
    const TypedefMap kTypedefs = PackageScoped(typedefs_, *pkg);
    const auto kDims = PackageScoped(td_array_dims_, *pkg);
    const NameSet kClasses = PackageScopeClassNames(*pkg, class_names_);
    const ScopeMap kConstants = PackageConstants(cu_param_scope_, *pkg);
    const TypeShapeTables kTables{kTypedefs, kDims, kClasses};
    const AggregateShapeCtx kCtx{kTables, &kConstants, diag_};
    const DeclaredTypeVisit kCheck =
        UnitDeclaredTypeCheck(kCtx, kCovergroups, kFindModule);
    for (const ModuleItem* item : pkg->items)
      ForEachItemDeclaredType(item, kCheck);
  }
}

void Elaborator::ValidatePerDeclarationRulesInUnitScopes() {
  ValidateUnitScopeTypeRefArgs();
  ElaborateUnitScopeProcedures();

  ValidatePerDeclarationRulesInScopeItems(unit_->cu_items);
  CheckUnitLetActualTypes();
  for (const auto* pkg : unit_->packages) {
    ValidatePerDeclarationRulesInScopeItems(pkg->items);
  }
  ValidateAssocIndexSelectInUnitScopes();
  ValidateArrayAssignmentsInUnitScopes();
  CheckUnitNettypeUses(unit_, nettype_names_, diag_);
  CheckUnitScopeDeclaredTypes();
  const UnitScopeNames kNames{cu_scope_names_, cu_param_scope_, typedefs_,
                              class_names_};
  if (units_.views.empty()) {
    ReportUnresolvedInUnitSubroutines(unit_, kNames, pkg_provided_names_,
                                      diag_);
  }
  ReportUnresolvedInPackageSubroutines(unit_, kNames, pkg_provided_names_,
                                       diag_);
  for (const auto* cls : unit_->classes) {
    ValidatePerDeclarationRulesInUnitClass(cls);
  }
}

}  // namespace delta
