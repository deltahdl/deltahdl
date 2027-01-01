#include "elaborator/sequence_bound_actuals.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <functional>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/assertion_body_slots.h"
#include "elaborator/assertion_walk.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/property_rewrite.h"
#include "elaborator/rtlir.h"
#include "elaborator/unit_param_values.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "parser/expr_substitute.h"

namespace delta {

namespace {

using SiteNames = std::unordered_map<std::string_view, bool>;
using VisitExpr = std::function<void(const Expr*)>;
using ConstantByName = std::function<std::optional<bool>(std::string_view)>;

class AssertionTextWalk {
 public:
  AssertionTextWalk(VisitExpr on_bound, VisitExpr on_operand)
      : on_bound_(std::move(on_bound)), on_operand_(std::move(on_operand)) {}

  void Declaration(const ModuleItem* decl) const {
    Body(decl->seq_linear);
    Events(decl->seq_clock);
    Operand(decl->prop_body_expr);
    Value(decl->prop_disable_iff);
    Events(decl->prop_clock);
    Tree(decl->prop_body_tree);
  }

  void Tree(const PropertyExprNode* root) const {
    ForEachTreeNode(root, [this](const PropertyExprNode& node) {
      Operand(node.boolean);
      for (const auto& values : node.case_values) {
        for (const Expr* value : values) Value(value);
      }
      Events(node.clock);
      if (node.sequence != nullptr) Declaration(node.sequence);
    });
  }

  void Events(const std::vector<EventExpr>& events) const {
    for (const EventExpr& ev : events) {
      Operand(ev.signal);
      Value(ev.iff_condition);
    }
  }

  void Operand(const Expr* e) const {
    if (e == nullptr) return;
    on_operand_(e);
    Tree(e->property_actual);
    if (e->kind == ExprKind::kCall && e->with_expr == nullptr) {
      for (const Expr* actual : e->args) Operand(actual);
    }
    Value(e);
  }

  void Value(const Expr* e) const {
    if (e == nullptr) return;
    if (!SequenceMethodOf(e).empty()) {
      Operand(e->lhs);
      return;
    }
    ForEachExprChild(e, [this](const Expr* child) { Value(child); });
  }

 private:
  void Bounds(const SeqCycleDelay& bounds) const {
    on_bound_(bounds.min_expr);
    on_bound_(bounds.max_expr);
  }

  void Body(const SeqLinearBody& body) const {
    ForEachBody(body, [this](const SeqLinearBody& part) {
      for (const Expr* operand : part.operands) Operand(operand);
      for (const SeqCycleDelay& delay : part.delays) Bounds(delay);
      for (const SeqRepetition& repetition : part.repetitions) {
        Bounds(repetition);
      }
      for (const auto& clock : part.clocks) Events(clock);
    });
    ForEachBodyExpr(body, [this](const Expr* e) { Value(e); });
  }

  VisitExpr on_bound_;
  VisitExpr on_operand_;
};

bool ReadsValueOf(const Expr* e, std::string_view name) {
  if (e == nullptr) return false;
  if (e->kind == ExprKind::kSystemCall && IsConstantWhateverItsArguments(e)) {
    return false;
  }
  if (e->kind == ExprKind::kMemberAccess) return ReadsValueOf(e->lhs, name);
  return IsNameRef(e, name) || AnyExprChild(e, [name](const Expr* child) {
           return ReadsValueOf(child, name);
         });
}

SiteNames NamesDeclaredBy(const ModuleItem* decl) {
  SiteNames names;
  for (std::string_view name : AssertionBoundNames(decl)) names[name] = false;
  for (std::string_view formal : decl->prop_formals) names[formal] = true;
  return names;
}

bool NamesAnInstance(const Expr* e, const SiteNames& hidden) {
  if (e->kind == ExprKind::kCall && e->callee.empty() && e->lhs == nullptr) {
    return false;
  }
  return !hidden.contains(InstanceDeclName(e));
}

const ModuleItem* InstancedBy(const Expr* e, const SiteNames& hidden,
                              const PropertyRegistry& registry) {
  return NamesAnInstance(e, hidden) ? registry.FindVisible(e) : nullptr;
}

class BoundReach {
 public:
  BoundReach(const PropertyRegistry& registry,
             const std::vector<ModuleItem*>& items)
      : registry_(registry), items_(items) {}

  bool Reaches(const ModuleItem* decl, std::string_view formal) {
    if (!seen_.emplace(decl, formal).second) return false;
    const SiteNames kOwn = NamesDeclaredBy(decl);
    const bool kStandsHere = std::ranges::contains(items_, decl);
    bool reaches = false;
    const AssertionTextWalk kWalk(
        [&](const Expr* bound) {
          reaches = reaches || ReadsValueOf(bound, formal);
        },
        [&](const Expr* e) {
          if (reaches || !NamesAnInstance(e, kOwn)) return;
          reaches = PassesToABound(e,
                                   kStandsHere ? registry_.FindVisible(e)
                                               : registry_.FindInstance(e),
                                   formal);
        });
    kWalk.Declaration(decl);
    return reaches;
  }

 private:
  bool PassesToABound(const Expr* instance, const ModuleItem* callee,
                      std::string_view formal) {
    if (callee == nullptr) return false;
    for (const auto& [kInner, kActual] :
         BindActuals(callee->prop_formals, instance)) {
      if (ReadsValueOf(kActual, formal) && Reaches(callee, kInner)) return true;
    }
    return false;
  }

  const PropertyRegistry& registry_;
  const std::vector<ModuleItem*>& items_;
  std::set<std::pair<const ModuleItem*, std::string_view>> seen_;
};

bool IsPort(std::string_view name, const RtlirModule& mod) {
  return std::ranges::any_of(
      mod.ports, [name](const RtlirPort& port) { return port.Declares(name); });
}

std::optional<bool> IsConstantName(std::string_view name, const SiteNames& own,
                                   const BoundActualScope& scope) {
  const auto kOwn = own.find(name);
  if (kOwn != own.end()) return kOwn->second;
  const NearestDeclaration kNearest =
      NearestDeclarationOf(name, scope.mod, scope.blocks);
  if (kNearest.param != nullptr) return true;
  if (kNearest.net != nullptr) return false;
  if (kNearest.variable != nullptr) return kNearest.variable->is_enum_constant;
  if (NamesAValue(kNearest)) return std::nullopt;
  if (std::ranges::contains(scope.mod.settled_formals, name)) return true;
  if (IsPort(name, scope.mod)) return false;
  return std::nullopt;
}

bool IsConstantNaming(const Expr* actual, ScopeMap constants,
                      const ConstantByName& is_constant_name) {
  bool is_a_variable = false;
  auto settle = [&](const Expr* e) {
    if (e->kind != ExprKind::kIdentifier || !e->scope_prefix.empty()) return;
    const std::optional<bool> kConstant = is_constant_name(e->text);
    if (!kConstant) return;
    if (*kConstant) {
      constants.try_emplace(e->text, 0);
    } else {
      constants.erase(e->text);
      if (e == actual) is_a_variable = true;
    }
  };
  ForEachExprUnder(actual, settle);
  return IsConstantExpr(actual, constants) ||
         (!is_a_variable && NamesUnitParam(actual));
}

bool IsConstantAt(const Expr* actual, const SiteNames& own,
                  const BoundActualScope& scope) {
  return IsConstantNaming(actual, scope.constants, [&](std::string_view name) {
    return IsConstantName(name, own, scope);
  });
}

const ModuleItem* ItemNamed(const std::vector<ModuleItem*>& items,
                            std::string_view name) {
  const auto kItem = std::ranges::find(items, name, &ModuleItem::name);
  return kItem == items.end() ? nullptr : *kItem;
}

bool IsUnitConstant(std::string_view name, const CompilationUnit& unit) {
  if (const ModuleItem* item = ItemNamed(unit.cu_items, name)) {
    return item->kind == ModuleItemKind::kParamDecl;
  }
  return FindUnitParamValueInTheCompilationUnit(name) != nullptr;
}

bool IsPackageConstant(std::string_view name, const PackageDecl& pkg) {
  if (ItemNamed(pkg.items, name) != nullptr) return false;
  const UnitNamePrefixGuard kInPackage(pkg.name);
  return FindUnitParamValueOwn(name) != nullptr;
}

bool StandsBetween(const Expr* e, SourceLoc from, SourceLoc to) {
  if (e == nullptr) return false;
  const auto kPlace = [](const SourceLoc& loc) {
    return std::tuple(loc.file_id, loc.line, loc.column);
  };
  const auto kAt = kPlace(e->range.start);
  return kPlace(from) <= kAt && kAt < kPlace(to);
}

void EnterDeclaredNames(const Stmt* s, SiteNames& names) {
  std::unordered_set<std::string_view> declared;
  CollectBlockItemDeclaredNames(s, declared);
  for (std::string_view name : declared) names[name] = true;
  if (s->kind == StmtKind::kVarDecl) names[s->var_name] = s->var_is_param;
}

void EnterStatementNames(const Stmt* s, SiteNames& names) {
  ForEachChildStmt(s, [&names](const Stmt* sub) {
    if (sub != nullptr && DeclaresInBlock(*sub)) EnterDeclaredNames(sub, names);
  });
  for (size_t i = 0; i < s->for_init_types.size(); ++i) {
    if (s->for_init_types[i].kind != DataTypeKind::kImplicit) {
      names[s->for_inits[i]->lhs->text] = false;
    }
  }
  for (std::string_view index : s->foreach_vars) names[index] = false;
}

std::string QuotedName(const Expr* e) {
  return e->kind == ExprKind::kIdentifier ? std::format(" '{}'", e->text) : "";
}

struct AssertionText {
  const Expr* property;
  SourceLoc start;
  const std::vector<EventExpr>& clock;
  const Expr* disable;
};

struct BoundActualCheck {
  const std::vector<ModuleItem*>& items;
  const BoundActualScope& scope;
  const PropertyRegistry& registry;
  const VaryingDefaults& varying;
  DiagEngine& diag;

  void Omission(const Expr* e, const ModuleItem* callee,
                const ActualsByFormal& written) const {
    const bool kIsSequence = callee->kind == ModuleItemKind::kSequenceDecl;
    for (size_t i = 0; i < callee->prop_formals.size(); ++i) {
      if (callee->prop_formal_has_default[i]) continue;
      const auto kGiven = written.find(callee->prop_formals[i]);
      if (kGiven != written.end() && kGiven->second != nullptr) continue;
      diag.ErrorOnce(e->range.start,
                     std::format("{} instance omits an actual argument for a "
                                 "formal that has no default",
                                 kIsSequence ? "sequence" : "property"),
                     kIsSequence ? Subclause("16.8") : Subclause("16.12"));
    }
  }

  void Instance(const Expr* e, const SiteNames& own) const {
    const ModuleItem* callee = InstancedBy(e, own, registry);
    if (callee == nullptr) return;
    ActualsByFormal written = BindActuals(callee->prop_formals, e);
    Omission(e, callee, written);
    for (size_t i = 0; i < callee->prop_formals.size(); ++i) {
      std::string_view formal = callee->prop_formals[i];
      if (!BoundReach(registry, items).Reaches(callee, formal)) continue;
      const Expr* actual = written[formal];
      const bool kWritten = actual != nullptr;
      if (!kWritten) actual = callee->prop_formal_defaults[i];
      if (kWritten ? IsConstantAt(actual, own, scope)
                   : !varying.contains(actual)) {
        continue;
      }
      diag.ErrorOnce(
          e->range.start,
          std::format("the actual argument{} bound to the formal '{}' of {} "
                      "'{}' is not an elaboration-time constant, and the "
                      "formal is written in a cycle delay or a repetition "
                      "bound",
                      QuotedName(actual), formal,
                      callee->kind == ModuleItemKind::kSequenceDecl
                          ? "sequence"
                          : "property",
                      callee->name),
          Subclause("16.8"));
    }
  }

  AssertionTextWalk WalkAmong(const SiteNames& own) const {
    return {[](const Expr*) {},
            [this, &own](const Expr* e) { Instance(e, own); }};
  }

  void Declaration(const ModuleItem* decl) const {
    const SiteNames kOwn = NamesDeclaredBy(decl);
    WalkAmong(kOwn).Declaration(decl);
    for (const Expr* actual : decl->prop_formal_defaults) {
      WalkAmong({}).Operand(actual);
    }
  }

  void Assertion(const AssertionText& text, const SiteNames& own) const {
    const AssertionTextWalk kWalk = WalkAmong(own);
    kWalk.Operand(text.property);
    const auto kWrittenHere = [&](const Expr* e) {
      return StandsBetween(e, text.start, text.property->range.start);
    };
    if (kWrittenHere(text.disable)) kWalk.Value(text.disable);
    for (const EventExpr& ev : text.clock) {
      if (kWrittenHere(ev.signal)) kWalk.Operand(ev.signal);
      if (kWrittenHere(ev.iff_condition)) kWalk.Value(ev.iff_condition);
    }
  }

  void Statement(const Stmt* s, const SiteNames& outer) const {
    if (s == nullptr) return;
    SiteNames own = outer;
    EnterStatementNames(s, own);
    const AssertionTextWalk kWalk = WalkAmong(own);
    if (s->assert_instance != nullptr) {
      Assertion({.property = s->assert_instance,
                 .start = s->range.start,
                 .clock = s->assert_clock,
                 .disable = s->assert_disable_iff},
                own);
    } else {
      ForEachChildExpr(s, [&kWalk](const Expr* e) { kWalk.Value(e); });
      kWalk.Events(s->events);
      kWalk.Operand(s->assert_expr);
      kWalk.Value(s->assert_disable_iff);
      kWalk.Tree(s->assert_property);
      kWalk.Events(s->assert_clock);
      if (s->assert_sequence != nullptr) kWalk.Declaration(s->assert_sequence);
    }
    ForEachChildStmt(s, [&](const Stmt* sub) { Statement(sub, own); });
  }

  void Procedure(const ModuleItem* item) const {
    SiteNames own;
    for (const FunctionArg& arg : item->func_args) own[arg.name] = false;
    for (const Stmt* s : item->func_body_stmts) {
      if (DeclaresInBlock(*s)) EnterDeclaredNames(s, own);
    }
    if (IsProceduralItemKind(item->kind)) {
      WalkAmong(own).Events(item->sensitivity);
    }
    for (const Stmt* s : item->func_body_stmts) Statement(s, own);
    Statement(item->body, own);
  }

  void Item(const ModuleItem* item) const {
    if (item->kind == ModuleItemKind::kSequenceDecl ||
        item->kind == ModuleItemKind::kPropertyDecl) {
      Declaration(item);
    } else if (item->assert_expr != nullptr &&
               InstancedBy(item->assert_expr, {}, registry) != nullptr) {
      Assertion(
          {.property = item->assert_expr,
           .start = item->loc,
           .clock = item->sensitivity,
           .disable = item->body == nullptr ? nullptr
                                            : item->body->assert_disable_iff},
          {});
      Statement(item->assert_pass_stmt, {});
      Statement(item->assert_fail_stmt, {});
    } else {
      WalkAmong({}).Events(item->clocking_event);
      for (const ModuleItem* decl : item->clocking_decls) Declaration(decl);
      Procedure(item);
    }
  }
};

void RecordDefaults(const std::vector<ModuleItem*>& items,
                    const std::function<bool(const Expr*)>& is_constant,
                    VaryingDefaults& varying) {
  for (const ModuleItem* item : items) {
    RecordDefaults(item->clocking_decls, is_constant, varying);
    for (const Expr* actual : item->prop_formal_defaults) {
      if (actual == nullptr || is_constant(actual)) {
        varying.erase(actual);
      } else {
        varying.insert(actual);
      }
    }
  }
}

}  // namespace

bool IsConstantAtSite(const Expr* actual, const BoundActualScope& scope) {
  return actual != nullptr && IsConstantAt(actual, {}, scope);
}

void RecordUnitVaryingDefaults(const CompilationUnit& unit,
                               const ScopeMap& constants,
                               VaryingDefaults& varying) {
  RecordDefaults(
      unit.cu_items,
      [&](const Expr* actual) {
        return IsConstantNaming(actual, constants, [&](std::string_view name) {
          return IsUnitConstant(name, unit);
        });
      },
      varying);
  for (const PackageDecl* pkg : unit.packages) {
    RecordDefaults(
        pkg->items,
        [&](const Expr* actual) {
          return IsConstantNaming(actual, constants,
                                  [&](std::string_view name) {
                                    return IsPackageConstant(name, *pkg);
                                  });
        },
        varying);
  }
}

void RecordVaryingDefaults(const std::vector<ModuleItem*>& items,
                           const BoundActualScope& scope,
                           VaryingDefaults& varying) {
  RecordDefaults(
      items,
      [&scope](const Expr* actual) { return IsConstantAt(actual, {}, scope); },
      varying);
}

void ReportSequenceActuals(const std::vector<ModuleItem*>& items,
                           const BoundActualScope& scope,
                           const PropertyRegistry& registry,
                           const VaryingDefaults& varying, DiagEngine& diag) {
  const BoundActualCheck kCheck{.items = items,
                                .scope = scope,
                                .registry = registry,
                                .varying = varying,
                                .diag = diag};
  for (const ModuleItem* item : items) kCheck.Item(item);
}

}  // namespace delta
