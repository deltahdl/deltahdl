#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/type_eval.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "simulator/class_object.h"
#include "simulator/constraint_solver.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_randomize_internal.h"
#include "simulator/evaluation.h"
#include "simulator/expr_walk.h"
#include "simulator/variable.h"

namespace delta {

static void AddSoft(std::unique_ptr<ConstraintExpr> inner,
                    std::vector<std::string> ref_vars, RandomizeCtx& rc,
                    ConstraintBlock& block) {
  ConstraintExpr sc;
  sc.kind = ConstraintKind::kSoft;
  sc.var_name = inner->var_name;
  sc.ref_vars = std::move(ref_vars);
  sc.inner = inner.get();
  rc.soft_inners.push_back(std::move(inner));
  block.constraints.push_back(std::move(sc));
}

static void AddSoftRelation(const Expr* rel, std::vector<RandInfo>& rands,
                            RandomizeCtx& rc, ConstraintBlock& block) {
  bool gated = rel->kind == ExprKind::kBinary && rel->op == TokenKind::kArrow;
  auto inner = std::make_unique<ConstraintExpr>();
  if (!gated) {
    *inner = TranslateRelation(rel, rands, rc, false);
  } else if (!TryJointRelation(rel, rands, rc, false, *inner)) {
    *inner = SoftImplication(rel, rands, rc);
  }
  std::vector<std::string> ref_vars = inner->ref_vars;
  AddSoft(std::move(inner), std::move(ref_vars), rc, block);
}

static void AddSoftDist(const ConstraintDistRef& ref, RandomizeCtx& rc,
                        ConstraintBlock& block) {
  auto inner = std::make_unique<ConstraintExpr>();
  if (!BuildDistConstraint(ref, rc, *inner)) return;
  std::vector<std::string> ref_vars{inner->var_name};
  AddSoft(std::move(inner), std::move(ref_vars), rc, block);
}

static void AddDirective(const ConstraintDisableSoftRef& directive,
                         std::vector<RandInfo>& rands, RandomizeCtx& rc,
                         ConstraintBlock& block) {
  ConstraintExpr ce;
  ce.kind = ConstraintKind::kDisableSoft;
  ce.var_name = std::string(directive.name);
  if (directive.condition != nullptr)
    SetDirectiveCondition(directive.condition, rands, rc, ce);
  block.constraints.push_back(std::move(ce));
}

static void AddSoftSteps(const ClassMember* m, std::vector<RandInfo>& rands,
                         RandomizeCtx& rc, ConstraintBlock& block) {
  for (const ConstraintSoftStep& step : m->constraint_soft_order) {
    if (step.kind == ConstraintSoftKind::kRelation) {
      AddSoftRelation(m->constraint_soft_exprs[step.index], rands, rc, block);
    } else if (step.kind == ConstraintSoftKind::kDist) {
      AddSoftDist(m->constraint_soft_dist_refs[step.index], rc, block);
    } else {
      AddDirective(m->constraint_disable_soft_refs[step.index], rands, rc,
                   block);
    }
  }
}

namespace {

struct SelectedIndexes {
  int64_t low;
  int64_t high;
};

SelectedIndexes IndexesOf(const Expr& select, RandomizeCtx& rc) {
  ConstraintEvalScope scope(rc.obj, rc.ctx);
  auto bound = [&rc](const Expr* e) {
    return SelectBoundValue(EvalExpr(e, rc.ctx, rc.arena));
  };
  const int64_t kFirst = bound(select.index);
  if (select.index_end == nullptr) return {.low = kFirst, .high = kFirst};
  const int64_t kSecond = bound(select.index_end);
  if (select.is_part_select_plus) {
    return {.low = kFirst, .high = kFirst + kSecond - 1};
  }
  if (select.is_part_select_minus) {
    return {.low = kFirst - kSecond + 1, .high = kFirst};
  }
  return {.low = std::min(kFirst, kSecond), .high = std::max(kFirst, kSecond)};
}

std::string PathFromThis(const Expr* e) {
  constexpr std::string_view kThisPrefix = "this.";
  std::string path = OperandPath(e);
  if (path.starts_with(kThisPrefix)) path.erase(0, kThisPrefix.size());
  return path;
}

std::vector<std::string> UniqueMemberKeys(const Expr* item, RandomizeCtx& rc) {
  std::vector<std::string> keys;
  if (item->kind != ExprKind::kSelect) {
    keys.push_back(PathFromThis(item));
    return keys;
  }
  const SelectedIndexes kIndexes = IndexesOf(*item, rc);
  for (const std::string& array : UniqueMemberKeys(item->base, rc)) {
    for (int64_t i = kIndexes.low; i <= kIndexes.high; ++i)
      keys.push_back(ClassArrayElementKey(array, i));
  }
  return keys;
}

void AddVariablesNamed(const std::string& key, std::vector<RandInfo>& rands,
                       const RandomizeCtx& rc, std::vector<std::string>& out) {
  if (IsJointVariable(key, rc) || FindRand(rands, key) != nullptr) {
    out.push_back(key);
    return;
  }
  const std::string kElements = key + "[";
  for (const RandInfo& ri : rc.joint != nullptr ? rc.joint->rands : rands) {
    if (ri.name.starts_with(kElements)) out.push_back(ri.name);
  }
}

bool NamesOwnMember(const Expr& access) {
  return access.is_scope_resolution ||
         (access.lhs->kind == ExprKind::kIdentifier &&
          access.lhs->text == "super");
}

void AddVariablesRead(const Expr* e, std::vector<RandInfo>& rands,
                      const RandomizeCtx& rc, std::vector<std::string>& out) {
  bool done = false;
  ForEachSubExprWhere(
      e,
      [&](const Expr* sub) {
        const size_t kBefore = out.size();
        AddVariablesNamed(PathFromThis(sub), rands, rc, out);
        done = out.size() != kBefore;
        if (done || sub->kind != ExprKind::kMemberAccess) return;
        AddVariablesRead(NamesOwnMember(*sub) ? sub->rhs : sub->lhs, rands, rc,
                         out);
        done = true;
      },
      [&done](const Expr*) { return !done; });
}

}  // namespace

static void AddUniqueConstraints(const ClassMember* m,
                                 std::vector<RandInfo>& rands, RandomizeCtx& rc,
                                 ConstraintBlock& block) {
  for (const auto& group : m->constraint_unique_refs) {
    ConstraintExpr ce;
    ce.kind = ConstraintKind::kUnique;
    for (const Expr* item : group) {
      for (const std::string& key : UniqueMemberKeys(item, rc))
        AddVariablesNamed(key, rands, rc, ce.unique_vars);
    }
    ce.ref_vars = ce.unique_vars;
    block.constraints.push_back(std::move(ce));
  }
}

static std::vector<std::string> ResolveOrderedNames(
    const std::vector<ConstraintSolveBeforeEntry>& entries,
    std::vector<RandInfo>& rands, const RandomizeCtx& rc) {
  std::vector<std::string> names;
  for (const auto& e : entries) {
    if (e.is_simple && FindRand(rands, e.name)) {
      names.push_back(std::string(e.name));
      continue;
    }
    if (e.handles.empty()) continue;
    std::string path;
    for (std::string_view handle : e.handles) path += std::string(handle) + ".";
    path += e.name;
    if (IsJointVariable(path, rc)) names.push_back(std::move(path));
  }
  return names;
}

static void AddSolveBeforeOrderings(const ClassMember* m,
                                    std::vector<RandInfo>& rands,
                                    const RandomizeCtx& rc,
                                    ConstraintSolver& solver) {
  for (const auto& ref : m->constraint_solve_before_refs) {
    std::vector<std::string> before =
        ResolveOrderedNames(ref.before, rands, rc);
    std::vector<std::string> after = ResolveOrderedNames(ref.after, rands, rc);
    if (!before.empty() && !after.empty()) solver.AddSolveBefore(before, after);
  }
}

static void AddFunctionArgPriorities(const ClassMember* m,
                                     std::vector<RandInfo>& rands,
                                     RandomizeCtx& rc,
                                     ConstraintSolver& solver) {
  for (const Expr* written : m->constraint_exprs) {
    const Expr* rel = ResolveArraySizes(written, rc);
    std::vector<std::string> passed;
    ForEachSubExpr(rel, [&](const Expr* call) {
      if (call->kind != ExprKind::kCall || call->with_expr != nullptr) return;
      for (const Expr* arg : call->args)
        AddVariablesRead(arg, rands, rc, passed);
    });
    if (passed.empty()) continue;
    std::vector<std::string> others;
    AddVariablesRead(rel, rands, rc, others);
    std::erase_if(others, [&passed](const std::string& name) {
      return std::ranges::find(passed, name) != passed.end();
    });
    solver.AddFunctionArgPriority(passed, others);
  }
}

void AddConstraintMember(const ClassMember* m, std::vector<RandInfo>& rands,
                         RandomizeCtx& rc, ConstraintSolver& solver) {
  ConstraintBlock block;
  block.name = std::string(m->name);
  block.enabled = IsObjectConstraintActive(rc.obj, m->name);
  block.constraints.reserve(m->constraint_exprs.size() +
                            m->constraint_dist_refs.size() +
                            m->constraint_soft_order.size());
  for (const Expr* rel : m->constraint_exprs) {
    block.constraints.push_back(
        TranslateRelation(rel, rands, rc, block.enabled));
  }
  AddForeachConstraints(m, rands, rc, block);
  for (const auto& ref : m->constraint_dist_refs) {
    ConstraintExpr ce;
    if (BuildDistConstraint(ref, rc, ce)) block.constraints.push_back(ce);
  }
  AddSoftSteps(m, rands, rc, block);
  AddUniqueConstraints(m, rands, rc, block);
  AddSolveBeforeOrderings(m, rands, rc, solver);
  AddFunctionArgPriorities(m, rands, rc, solver);

  solver.AddConstraintBlock(block);
}

static bool ConstraintMemberContributes(const ClassMember* m) {
  return !m->constraint_exprs.empty() || !m->constraint_dist_refs.empty() ||
         !m->constraint_foreach_refs.empty() ||
         !m->constraint_soft_order.empty() ||
         !m->constraint_unique_refs.empty() ||
         !m->constraint_solve_before_refs.empty();
}

static std::vector<const ClassMember*> CollectLevelConstraints(
    const ClassTypeInfo* lvl, std::unordered_set<std::string_view>& replaced) {
  std::vector<const ClassMember*> level_members;
  for (const ClassMember* m : lvl->decl->members) {
    if (m->kind != ClassMemberKind::kConstraint) continue;
    if (!replaced.insert(m->name).second) continue;
    if (ConstraintMemberContributes(m)) level_members.push_back(m);
  }
  return level_members;
}

std::vector<const ClassMember*> ConstraintMembersInOrder(
    const ClassTypeInfo* type) {
  std::unordered_set<std::string_view> replaced;
  std::vector<std::vector<const ClassMember*>> per_level;
  for (const auto* lvl = type; lvl != nullptr; lvl = lvl->parent) {
    per_level.push_back(CollectLevelConstraints(lvl, replaced));
  }
  std::vector<const ClassMember*> members;
  for (auto it = per_level.rbegin(); it != per_level.rend(); ++it)
    members.insert(members.end(), it->begin(), it->end());
  return members;
}

void CollectConstraintBlocks(const ClassTypeInfo* type,
                             std::vector<RandInfo>& rands, RandomizeCtx& rc,
                             ConstraintSolver& solver) {
  for (const ClassMember* m : ConstraintMembersInOrder(type))
    AddConstraintMember(m, rands, rc, solver);
}

}  // namespace delta
