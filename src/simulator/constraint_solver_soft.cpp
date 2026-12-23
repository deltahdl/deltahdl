#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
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
  return c.kind == ConstraintKind::kSoft && SoftHonored(c);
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

namespace {

void VisitDisableSoftConstraint(
    const ConstraintExpr& c, std::vector<const ConstraintExpr*>& seen_soft,
    std::unordered_set<const ConstraintExpr*>& disabled_soft) {
  if (c.kind == ConstraintKind::kSoft) {
    seen_soft.push_back(&c);
  } else if (c.kind == ConstraintKind::kDisableSoft) {
    for (const auto* s : seen_soft) {
      if (SoftDirectlyReferences(*s, c.var_name)) disabled_soft.insert(s);
    }
  }
}

}  // namespace

void ConstraintSolver::ComputeDisabledSoft() {
  disabled_soft_.clear();

  std::vector<const ConstraintExpr*> seen_soft;
  for (const auto& block : blocks_) {
    if (!block.enabled) continue;
    for (const auto& c : block.constraints) {
      VisitDisableSoftConstraint(c, seen_soft, disabled_soft_);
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
