#include <cstdint>
#include <functional>
#include <string>
#include <unordered_map>
#include <vector>

#include "simulator/constraint_solver.h"
#include "simulator/constraint_solver_internal.h"

namespace delta {

void ConstraintSolver::DrawArraySizeVariables(
    const std::function<int64_t(RandVariable&)>& gen) {
  for (const std::string& name : array_sizes_) {
    if (values_.contains(name)) continue;
    RandVariable& size = variables_.at(name);
    values_[name] = SizeIsUnconstrained(size)
                        ? size.size_when_unconstrained.value_or(0)
                        : gen(size);
  }
}

bool ConstraintSolver::SizeConstraintsHold() {
  std::vector<const ConstraintExpr*> hard;
  std::vector<const ConstraintExpr*> soft;
  CollectConstraints(blocks_, hard, soft);
  for (const std::string& name : array_sizes_) {
    for (const auto* c : hard) {
      if (ConfinedTo(*c, name) && !EvalConstraint(*c)) return false;
    }
  }
  return true;
}

std::unordered_map<std::string, int64_t> ConstraintSolver::DrawArraySizesOnce(
    const std::function<int64_t(RandVariable&)>& gen) {
  static constexpr int kMaxSizeAttempts = 500;
  std::unordered_map<std::string, int64_t> sizes;
  array_sizes_.clear();
  for (const auto& [kName, kVar] : variables_) {
    if (kVar.is_array_size) array_sizes_.push_back(kName);
  }
  if (array_sizes_.empty()) return sizes;
  for (int attempt = 0; attempt < kMaxSizeAttempts; ++attempt) {
    values_.clear();
    real_values_.clear();
    SeedInactiveVariables(variables_, values_, real_values_);
    ApplyDirectConstraints();
    SeedConditionalSofts();
    DrawArraySizeVariables(gen);
    if (SizeConstraintsHold()) break;
  }
  for (const std::string& name : array_sizes_) sizes[name] = values_.at(name);
  return sizes;
}

void ConstraintSolver::HoldArraySizes(
    const std::unordered_map<std::string, int64_t>& sizes) {
  for (const auto& [kName, kSize] : sizes) values_[kName] = kSize;
}

}  // namespace delta
