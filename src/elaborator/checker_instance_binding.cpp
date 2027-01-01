#include "elaborator/checker_instance_binding.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/assertion_walk.h"
#include "elaborator/checker_actual_rules.h"
#include "elaborator/const_eval.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/sequence_bound_actuals.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/expr_substitute.h"

namespace delta {

namespace {

ModuleDecl* PackageChecker(const CompilationUnit* unit, std::string_view pkg,
                           std::string_view name) {
  for (const PackageDecl* package : unit->packages) {
    if (package->name != pkg) continue;
    for (const ModuleItem* item : package->items) {
      const ModuleDecl* decl = item->nested_module_decl;
      if (item->kind == ModuleItemKind::kNestedModuleDecl && decl != nullptr &&
          decl->name == name && decl->decl_kind == ModuleDeclKind::kChecker) {
        return item->nested_module_decl;
      }
    }
  }
  return nullptr;
}

BoundCheckerFormal BoundTo(std::string_view name, const Expr* actual,
                           const BoundActualScope& scope) {
  return {.name = name,
          .value = ConstEvalInt(actual, scope.constants),
          .is_settled = IsConstantAtSite(actual, scope)};
}

}  // namespace

ModuleDecl* PackageCheckerNamedBy(const ModuleItem* item,
                                  const RtlirModule* mod,
                                  const CompilationUnit* unit) {
  if (!item->inst_scope.empty()) {
    return PackageChecker(unit, item->inst_scope, item->inst_module);
  }
  for (const RtlirImport& imp : mod->imports) {
    if (!imp.is_wildcard && imp.item_name != item->inst_module) continue;
    if (ModuleDecl* found =
            PackageChecker(unit, imp.package_name, item->inst_module)) {
      return found;
    }
  }
  return nullptr;
}

ModuleDecl* DeclarationSeenAtTheEndOf(const RtlirModule& target,
                                      std::string_view name,
                                      const CompilationUnit* unit) {
  for (const ModuleItem* item : target.decl->items) {
    if (item->kind == ModuleItemKind::kNestedModuleDecl &&
        item->nested_module_decl->name == name) {
      return item->nested_module_decl;
    }
  }
  const bool kReferredTo =
      std::ranges::any_of(target.children, [name](const RtlirModuleInst& own) {
        return own.module_name == name && !own.is_bound;
      });
  for (const RtlirImport& import : target.imports) {
    if (import.is_wildcard ? !kReferredTo : import.item_name != name) continue;
    if (ModuleDecl* const kFound =
            PackageChecker(unit, import.package_name, name)) {
      return kFound;
    }
  }
  return nullptr;
}

BoundCheckerFormals BindCheckerActuals(const ModuleItem* item,
                                       const ModuleDecl* decl,
                                       const BoundActualScope& scope) {
  BoundCheckerFormals bound;
  for (size_t i = 0; i < item->inst_ports.size(); ++i) {
    auto [name, actual] = item->inst_ports[i];
    if (name.empty() && i < decl->ports.size()) name = decl->ports[i].name;
    bound.push_back(BoundTo(name, actual, scope));
  }
  return bound;
}

ActualsByFormal CheckerTreeActuals(const ModuleItem* item,
                                   const ModuleDecl* decl) {
  ActualsByFormal actuals;
  for (size_t i = 0; i < item->inst_ports.size(); ++i) {
    auto [name, actual] = item->inst_ports[i];
    if (name.empty() && i < decl->ports.size()) name = decl->ports[i].name;
    if (actual != nullptr && actual->property_actual != nullptr) {
      actuals[name] = actual;
    }
  }
  return actuals;
}

void ReportActualsOnlyACheckerTakes(const RtlirModuleInst& inst,
                                    const ModuleItem* item, DiagEngine& diag) {
  if (inst.resolved->is_checker) return;
  for (const auto& [kName, kActual] : item->inst_ports) {
    if (kActual == nullptr ||
        (kActual->property_actual == nullptr && !IsEventActual(kActual))) {
      continue;
    }
    diag.Error(kActual->range.start,
               "port connection of instance '" + std::string(item->inst_name) +
                   "' is an event expression, a sequence or a property, "
                   "which only a checker's port takes",
               Subclause("23.3.2"));
  }
}

void SetCheckerConstantFormals(const ModuleDecl* decl,
                               const BoundCheckerFormals& bound,
                               const ScopeMap& scope, RtlirModule* mod) {
  const GenBlockPrefixes kNoBlocks;
  const BoundActualScope kDeclared{
      .mod = *mod, .blocks = kNoBlocks, .constants = scope};
  for (const PortDecl& port : decl->ports) {
    auto it = std::ranges::find(bound, port.name, &BoundCheckerFormal::name);
    const BoundCheckerFormal kFormal =
        it != bound.end() ? *it
                          : BoundTo(port.name, port.default_value, kDeclared);
    if (kFormal.value) {
      mod->constant_formals.emplace_back(port.name, *kFormal.value);
    }
    if (kFormal.is_settled) mod->settled_formals.push_back(port.name);
  }
}

namespace {

void CollectTargets(const Expr* lhs,
                    std::unordered_set<std::string_view>& names) {
  if (lhs == nullptr) return;
  if (lhs->kind == ExprKind::kIdentifier) {
    names.insert(lhs->text);
  } else if (lhs->kind == ExprKind::kConcatenation) {
    for (const Expr* e : lhs->elements) CollectTargets(e, names);
  } else if (lhs->kind == ExprKind::kSelect ||
             lhs->kind == ExprKind::kMemberAccess) {
    CollectTargets(lhs->kind == ExprKind::kSelect ? lhs->base : lhs->lhs,
                   names);
  }
}

std::unordered_set<std::string_view> AssignedCheckerVariables(
    const ModuleDecl* decl) {
  std::unordered_set<std::string_view> assigned;
  for (const ModuleItem* item : decl->items) {
    if (item->kind == ModuleItemKind::kContAssign) {
      CollectTargets(item->assign_lhs, assigned);
    }
    ForEachProceduralStmt(item, [&](const Stmt* s) {
      if (s->kind == StmtKind::kBlockingAssign ||
          s->kind == StmtKind::kNonblockingAssign) {
        CollectTargets(s->lhs, assigned);
      }
    });
  }
  return assigned;
}

}  // namespace

void SetCheckerFreeVariables(const ModuleDecl* decl, RtlirModule* mod) {
  const std::unordered_set<std::string_view> kAssigned =
      AssignedCheckerVariables(decl);
  for (const ModuleItem* item : decl->items) {
    if (item->kind != ModuleItemKind::kVarDecl || !item->is_rand) continue;
    if (item->init_expr == nullptr) {
      mod->random_initial_variables.push_back(item->name);
    }
    if (!item->data_type.is_const && kAssigned.count(item->name) == 0) {
      mod->free_variables.push_back(item->name);
    }
  }
}

void CheckCheckerInstForm(const ModuleItem* item, const ModuleDecl* child,
                          DiagEngine& diag) {
  if (child->decl_kind != ModuleDeclKind::kChecker) return;
  if (item->inst_param_assignment_written) {
    diag.Error(item->loc,
               std::format("checker '{}' cannot be instantiated with a "
                           "parameter value assignment",
                           item->inst_module),
               Subclause("A.4.1.4"));
  }
  if (item->inst_continues_list) {
    diag.Error(item->loc,
               std::format("checker '{}' is instantiated one instance to an "
                           "instantiation; '{}' after a ',' is a second",
                           item->inst_module, item->inst_name),
               Subclause("A.4.1.4"));
  }
  ValidateCheckerActuals(item, child, diag);
}

}  // namespace delta
