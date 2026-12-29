#include <algorithm>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>

#include "simulator/constraint_solver.h"
#include "simulator/constraint_solver_internal.h"

namespace delta {

namespace {

bool SoftDirectlyReferences(const ConstraintExpr& soft,
                            const std::string& var) {
  if (soft.var_name == var) return true;
  for (const auto& r : soft.ref_vars)
    if (r == var) return true;
  return false;
}

}  // namespace

bool ConstraintSolver::SoftSeedApplies(const ConstraintExpr& c) const {
  return c.kind == ConstraintKind::kSoft && !conditional_soft_.contains(&c) &&
         SoftHonored(c);
}

bool ConstraintSolver::SoftHonored(const ConstraintExpr& c) const {
  if (dropped_soft_.contains(&c) || disabled_soft_.contains(&c)) return false;
  auto conditions = conditional_soft_.find(&c);
  if (conditions == conditional_soft_.end()) return true;
  return std::ranges::all_of(
             conditions->second.reads,
             [this](const std::string& name) { return IsDecided(name); }) &&
         std::ranges::none_of(
             conditions->second.directives,
             [this](const ConstraintExpr* d) { return d->cond_fn(values_); });
}

bool ConstraintSolver::IsDecided(const std::string& name) const {
  return values_.contains(name) || real_values_.contains(name);
}

void ConstraintSolver::SeedHonoredSoft(const ConstraintExpr& inner) {
  if (inner.kind == ConstraintKind::kDist) {
    if (!HoldsStateValue(inner.var_name)) SeedDist(inner);
    return;
  }
  ApplyConcreteConstraint(inner, values_, rng_,
                          HoldsStateValue(inner.var_name));
}

namespace {

void NarrowBySoftBound(
    const ConstraintExpr& inner,
    const std::unordered_map<std::string, RandVariable>& variables,
    const std::unordered_map<std::string, int64_t>& values,
    std::unordered_map<std::string, RandVariable>& narrowed) {
  if (!IsComparison(inner.kind)) return;
  const RandVariable& var = variables.at(inner.var_name);
  if (!var.enabled || values.contains(inner.var_name)) return;
  RandVariable& dom = narrowed.try_emplace(inner.var_name, var).first->second;
  dom = Narrowed(dom, inner);
}

}  // namespace

void ConstraintSolver::SeedSoftBounds() {
  std::unordered_map<std::string, RandVariable> narrowed;
  auto fold = [&](const ConstraintExpr& c) {
    if (SoftSeedApplies(c))
      NarrowBySoftBound(*c.inner, variables_, values_, narrowed);
  };
  for (const auto& block : blocks_) {
    if (!block.enabled) continue;
    for (const auto& c : block.constraints) fold(c);
  }
  for (auto& [kName, dom] : narrowed) values_[kName] = GenerateRandValue(dom);
}

void ConstraintSolver::DrawUndecided(const std::string& name) {
  if (IsDecided(name)) return;
  RandVariable& var = variables_.at(name);
  if (var.is_real) {
    real_values_[name] = GenerateRandRealValue(var);
  } else {
    values_[name] = GenerateRandValue(var);
  }
}

bool ConstraintSolver::IsMetOnlyBySeeding(const ConstraintExpr& inner) const {
  return inner.kind == ConstraintKind::kDist ||
         inner.kind == ConstraintKind::kRealSet ||
         std::ranges::find(array_sizes_, inner.var_name) != array_sizes_.end();
}

void ConstraintSolver::SeedConditionalSofts() {
  if (conditional_soft_.empty()) return;
  auto seed = [&](const ConstraintExpr& c) {
    auto conditions = conditional_soft_.find(&c);
    if (conditions == conditional_soft_.end() || !IsMetOnlyBySeeding(*c.inner))
      return;
    for (const std::string& name : conditions->second.reads)
      DrawUndecided(name);
    if (SoftHonored(c)) SeedHonoredSoft(*c.inner);
  };
  for (const auto& block : blocks_) {
    for (const auto& c : block.constraints) seed(c);
  }
}

bool ConstraintSolver::SizeIsUnconstrained(const RandVariable& size) const {
  auto constrains = [&](const ConstraintExpr& c) {
    return c.kind == ConstraintKind::kSoft &&
           SoftDirectlyReferences(c, size.name) && SoftHonored(c);
  };
  return size.size_when_unconstrained &&
         std::ranges::none_of(blocks_, [&](const ConstraintBlock& block) {
           return block.enabled &&
                  std::ranges::any_of(block.constraints, constrains);
         });
}

bool ConstraintSolver::UnconstrainedSizesKept() const {
  return std::ranges::all_of(array_sizes_, [this](const std::string& name) {
    const RandVariable& size = variables_.at(name);
    return size.size_when_unconstrained == values_.at(name) ||
           !SizeIsUnconstrained(size);
  });
}

void ConstraintSolver::ReadDirective(
    const ConstraintExpr& directive,
    const std::vector<const ConstraintExpr*>& seen_soft) {
  static const std::vector<std::string> kReadsNone;
  const std::vector<std::string>& reads =
      directive.cond_refs ? *directive.cond_refs : kReadsNone;
  if (reads.empty() && directive.cond_fn && !directive.cond_fn(values_)) return;
  for (const ConstraintExpr* soft : seen_soft) {
    if (!SoftDirectlyReferences(*soft, directive.var_name)) continue;
    if (reads.empty()) {
      disabled_soft_.insert(soft);
      continue;
    }
    SoftConditions& conditions = conditional_soft_[soft];
    conditions.directives.push_back(&directive);
    conditions.reads.insert(conditions.reads.end(), reads.begin(), reads.end());
  }
}

void ConstraintSolver::ComputeDisabledSoft() {
  disabled_soft_.clear();
  conditional_soft_.clear();

  std::vector<const ConstraintExpr*> seen_soft;
  for (const auto& block : blocks_) {
    if (!block.enabled) continue;
    for (const auto& c : block.constraints) {
      if (c.kind == ConstraintKind::kSoft) seen_soft.push_back(&c);
      if (c.kind == ConstraintKind::kDisableSoft) ReadDirective(c, seen_soft);
    }
  }
}

bool ConstraintSolver::SolveBySoftPriority() {
  std::vector<const ConstraintExpr*> hard;
  std::vector<const ConstraintExpr*> soft;
  CollectConstraints(blocks_, hard, soft);

  dropped_soft_.clear();
  dropped_soft_.insert(soft.begin(), soft.end());
  for (auto it = soft.rbegin(); it != soft.rend(); ++it) {
    if (disabled_soft_.count(*it)) continue;
    dropped_soft_.erase(*it);
    if (HonoredBoundsConflict() || !SolveIterative()) {
      if (guard_error_) return false;
      dropped_soft_.insert(*it);
    }
  }

  return SolveIterative();
}

}  // namespace delta
