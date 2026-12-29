#include <cstddef>
#include <cstdint>
#include <random>
#include <string>
#include <vector>

#include "simulator/constraint_solver.h"
#include "simulator/constraint_solver_internal.h"

namespace delta {

namespace {

constexpr int kDrawsPerItem = 32;

constexpr size_t kNoItem = SIZE_MAX;

uint64_t SaturatingAdd(uint64_t a, uint64_t b) {
  return a > UINT64_MAX - b ? UINT64_MAX : a + b;
}

uint64_t DistItemWeight(const DistWeight& w, const RandVariable& var) {
  if (!w.is_range) return w.weight;
  const bool kEmpty = var.is_real ? w.real_hi < w.real_lo
                                  : ValueLess(var.is_signed, w.hi, w.lo);
  if (kEmpty) return 0;
  if (!w.per_element) return w.weight;
  const uint64_t kCount = SaturatingAdd(
      static_cast<uint64_t>(w.hi) - static_cast<uint64_t>(w.lo), 1);
  return w.weight > UINT64_MAX / kCount ? UINT64_MAX : w.weight * kCount;
}

int64_t DistItemRepresentative(const DistWeight& w) {
  return w.is_range ? w.lo : w.value;
}

size_t SelectDistItem(const std::vector<DistWeight>& weights,
                      const RandVariable& var, std::mt19937& rng) {
  uint64_t total = 0;
  for (const auto& w : weights)
    total = SaturatingAdd(total, DistItemWeight(w, var));
  if (total == 0) return kNoItem;
  std::uniform_int_distribution<uint64_t> select(0, total - 1);
  uint64_t pick = select(rng);
  size_t item = 0;
  uint64_t accum = DistItemWeight(weights[item], var);
  while (pick >= accum) {
    ++item;
    accum = SaturatingAdd(accum, DistItemWeight(weights[item], var));
  }
  return item;
}

bool DistValueCovered(const std::vector<DistWeight>& weights, int64_t v,
                      bool is_signed) {
  for (const auto& w : weights) {
    if (w.is_default) continue;
    if (w.is_range) {
      if (!ValueLess(is_signed, v, w.lo) && !ValueLess(is_signed, w.hi, v))
        return true;
    } else if (v == w.value) {
      return true;
    }
  }
  return false;
}

bool DistRealCovered(const std::vector<DistWeight>& weights, double v) {
  for (const auto& w : weights) {
    if (w.is_default) continue;
    if (w.is_range ? (w.real_lo <= v && v <= w.real_hi) : v == w.real_value)
      return true;
  }
  return false;
}

}  // namespace

bool ConfinedTo(const ConstraintExpr& c, const std::string& name) {
  bool names = c.var_name == name;
  if (!c.var_name.empty() && c.var_name != name) return false;
  if (!c.unique_vars.empty() || !c.reduce_vars.empty() || !c.size_var.empty()) {
    return false;
  }
  for (const auto& r : c.ref_vars) {
    if (r != name) return false;
    names = true;
  }
  for (const auto& sub : c.sub_constraints) {
    if (!ConfinedTo(sub, name)) return false;
  }
  return names;
}

int64_t ConstraintSolver::SampleDefaultValue(
    const std::vector<DistWeight>& weights, int64_t domain_lo,
    int64_t domain_hi, bool is_signed) {
  for (int attempt = 0; attempt < 1000; ++attempt) {
    int64_t v = DrawUniformInRange(is_signed, domain_lo, domain_hi, rng_);
    if (!DistValueCovered(weights, v, is_signed)) return v;
  }
  return domain_lo;
}

int64_t ConstraintSolver::DrawDistItem(const DistWeight& item,
                                       const std::vector<DistWeight>& weights,
                                       int64_t domain_lo, int64_t domain_hi,
                                       bool is_signed) {
  if (item.is_default)
    return SampleDefaultValue(weights, domain_lo, domain_hi, is_signed);
  if (item.is_range)
    return DrawUniformInRange(is_signed, item.lo, item.hi, rng_);
  return item.value;
}

bool ConstraintSolver::DistValueAdmissible(const std::string& name) const {
  auto refuses = [&](const ConstraintExpr& c) {
    return ConfinedTo(c, name) && !EvalConstraint(c);
  };
  for (const auto& block : blocks_) {
    if (!block.enabled) continue;
    for (const auto& c : block.constraints) {
      if (refuses(c)) return false;
    }
  }
  return true;
}

int64_t ConstraintSolver::SampleDist(const ConstraintExpr& c) {
  const RandVariable& var = variables_.at(c.var_name);
  std::vector<DistWeight> weights = c.dist_weights;
  int64_t v = DistItemRepresentative(weights.front());
  for (size_t item = SelectDistItem(weights, var, rng_); item != kNoItem;
       item = SelectDistItem(weights, var, rng_)) {
    int draws =
        weights[item].is_range || weights[item].is_default ? kDrawsPerItem : 1;
    for (int draw = 0; draw < draws; ++draw) {
      v = DrawDistItem(weights[item], weights, var.min_val, var.max_val,
                       var.is_signed);
      values_[c.var_name] = v;
      if (DistValueAdmissible(c.var_name)) return v;
    }
    weights[item].weight = 0;
  }
  return v;
}

double ConstraintSolver::DrawRealDistItem(
    const DistWeight& item, const std::vector<DistWeight>& weights,
    double domain_lo, double domain_hi) {
  if (item.is_default) {
    if (!(domain_lo < domain_hi)) return domain_lo;
    std::uniform_real_distribution<double> draw(domain_lo, domain_hi);
    for (int attempt = 0; attempt < 1000; ++attempt) {
      double v = draw(rng_);
      if (!DistRealCovered(weights, v)) return v;
    }
    return domain_lo;
  }
  if (!item.is_range) return item.real_value;
  if (!(item.real_lo < item.real_hi)) return item.real_lo;
  std::uniform_real_distribution<double> draw(item.real_lo, item.real_hi);
  return draw(rng_);
}

double ConstraintSolver::SampleRealDist(const ConstraintExpr& c) {
  const RandVariable& var = variables_.at(c.var_name);
  std::vector<DistWeight> weights = c.dist_weights;
  double v = weights.front().is_range ? weights.front().real_lo
                                      : weights.front().real_value;
  for (size_t item = SelectDistItem(weights, var, rng_); item != kNoItem;
       item = SelectDistItem(weights, var, rng_)) {
    int draws =
        weights[item].is_range || weights[item].is_default ? kDrawsPerItem : 1;
    for (int draw = 0; draw < draws; ++draw) {
      v = DrawRealDistItem(weights[item], weights, var.real_min, var.real_max);
      real_values_[c.var_name] = v;
      if (var.real_min <= v && v <= var.real_max &&
          DistValueAdmissible(c.var_name)) {
        return v;
      }
    }
    weights[item].weight = 0;
  }
  return v;
}

void ConstraintSolver::SeedDist(const ConstraintExpr& c) {
  if (variables_.at(c.var_name).is_real) {
    real_values_[c.var_name] = SampleRealDist(c);
    return;
  }
  values_[c.var_name] = SampleDist(c);
}

bool ConstraintSolver::RealSetHolds(const ConstraintExpr& c) const {
  auto drawn = real_values_.find(c.var_name);
  return drawn != real_values_.end() &&
         DistRealCovered(c.dist_weights, drawn->second);
}

void ConstraintSolver::RepairRealSet(const ConstraintExpr& c) {
  if (RealSetHolds(c) || HoldsStateValue(c.var_name)) return;
  SeedDist(c);
}

void ConstraintSolver::SeedDecidedRealSet(const ConstraintExpr& c) {
  if (c.kind == ConstraintKind::kRealSet) {
    RepairRealSet(c);
    return;
  }
  if (c.kind == ConstraintKind::kSoft) {
    if (SoftHonored(c)) SeedDecidedRealSet(*c.inner);
    return;
  }
  size_t count = c.sub_constraints.size();
  if (c.kind == ConstraintKind::kForeach) {
    count = ClampCountToSize(count, c.size_var, values_);
  } else if (c.kind != ConstraintKind::kImplication ||
             !HoldsAtDecidedValues(c, values_)) {
    return;
  }
  for (size_t i = 0; i < count; ++i) SeedDecidedRealSet(c.sub_constraints[i]);
}

void ConstraintSolver::SeedDecidedRealSets() {
  for (const auto& block : blocks_) {
    if (!block.enabled) continue;
    for (const auto& c : block.constraints) SeedDecidedRealSet(c);
  }
}

}  // namespace delta
