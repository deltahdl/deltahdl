#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

#include "simulator/constraint_solver.h"
#include "simulator/constraint_solver_internal.h"

namespace delta {

RandVariable Narrowed(const RandVariable& var, const ConstraintExpr& sub) {
  RandVariable narrowed = var;
  auto above = [&](int64_t c) {
    narrowed.min_val = narrowed.DomainMax(narrowed.min_val, c);
  };
  auto below = [&](int64_t c) {
    narrowed.max_val = narrowed.DomainMin(narrowed.max_val, c);
  };
  switch (sub.kind) {
    case ConstraintKind::kGreaterEqual:
      above(sub.lo);
      break;
    case ConstraintKind::kGreaterThan:
      above(static_cast<int64_t>(static_cast<uint64_t>(sub.lo) + 1));
      break;
    case ConstraintKind::kLessEqual:
      below(sub.lo);
      break;
    case ConstraintKind::kLessThan:
      below(static_cast<int64_t>(static_cast<uint64_t>(sub.lo) - 1));
      break;
    case ConstraintKind::kRange:
      above(sub.lo);
      below(sub.hi);
      break;
    default:
      break;
  }
  return narrowed;
}

bool IsComparison(ConstraintKind kind) {
  return kind == ConstraintKind::kGreaterEqual ||
         kind == ConstraintKind::kGreaterThan ||
         kind == ConstraintKind::kLessEqual ||
         kind == ConstraintKind::kLessThan || kind == ConstraintKind::kRange;
}

void ConstraintSolver::RepairConstraints() {
  for (const auto& block : blocks_) {
    if (!block.enabled) continue;
    for (const auto& c : block.constraints) RepairConstraint(c);
  }
}

void ConstraintSolver::RepairSoft(const ConstraintExpr& c) {
  if (!SoftHonored(c)) return;
  if (conditional_soft_.contains(&c)) {
    RepairConsequent(*c.inner);
  } else {
    RepairConstraint(*c.inner);
  }
}

void ConstraintSolver::RepairConstraint(const ConstraintExpr& c) {
  if (c.kind == ConstraintKind::kSoft) {
    RepairSoft(c);
    return;
  }
  if (c.kind == ConstraintKind::kCustom) {
    ApplyCustomRepair(c);
    return;
  }
  if (c.kind == ConstraintKind::kArrayReduction) {
    RepairReduction(c);
    return;
  }
  if (c.kind == ConstraintKind::kRealSet) {
    RepairRealSet(c);
    return;
  }
  if (c.kind == ConstraintKind::kForeach) {
    size_t count =
        ClampCountToSize(c.sub_constraints.size(), c.size_var, values_);
    for (size_t i = 0; i < count; ++i) RepairConstraint(c.sub_constraints[i]);
    return;
  }
  if (c.kind != ConstraintKind::kImplication || !c.cond_fn(values_)) {
    return;
  }
  for (const ConstraintExpr& sub : c.sub_constraints) RepairConsequent(sub);
}

static std::vector<int64_t> WithinDomain(const std::vector<int64_t>& members,
                                         const RandVariable& dom) {
  std::vector<int64_t> admitted;
  for (int64_t v : members)
    if (dom.DomainHolds(v)) admitted.push_back(v);
  return admitted;
}

void ConstraintSolver::DrawAmong(const std::string& name,
                                 const std::vector<int64_t>& members) {
  if (members.empty()) return;
  std::uniform_int_distribution<size_t> pick(0, members.size() - 1);
  values_[name] = members[pick(rng_)];
}

void ConstraintSolver::RepairConsequent(const ConstraintExpr& sub) {
  if (sub.kind == ConstraintKind::kCustom ||
      sub.kind == ConstraintKind::kImplication ||
      sub.kind == ConstraintKind::kArrayReduction ||
      sub.kind == ConstraintKind::kRealSet) {
    RepairConstraint(sub);
    return;
  }
  if (EvalConstraint(sub) || !RepairMayWrite(sub.var_name)) return;
  const RandVariable& var = variables_.at(sub.var_name);
  if (sub.kind == ConstraintKind::kEqual) {
    DrawAmong(sub.var_name, WithinDomain({sub.lo}, var));
    return;
  }
  if (sub.kind == ConstraintKind::kSetMembership) {
    DrawAmong(sub.var_name, WithinDomain(sub.set_values, var));
    return;
  }
  RandVariable narrowed = Narrowed(var, sub);
  if (!narrowed.DomainIsEmpty())
    values_[sub.var_name] = GenerateRandValue(narrowed);
}

std::vector<int64_t> StructuredCandidates(const RandVariable& var) {
  std::vector<int64_t> out{0, var.min_val, var.max_val};
  for (uint32_t i = 0; i < var.width && i < 63; ++i) {
    auto power = static_cast<int64_t>(uint64_t{1} << i);
    out.push_back(power);
    out.push_back(power - 1);
    out.push_back(power + 1);
    if (var.is_signed) out.push_back(-power);
  }
  return out;
}

bool ConstraintSolver::RepairMayWrite(const std::string& name) const {
  if (!repair_scope_.empty() && !repair_scope_.contains(name)) return false;
  const RandVariable& var = variables_.at(name);
  return var.enabled && !var.is_real && var.qualifier != RandQualifier::kRandc;
}

void ConstraintSolver::RepairFromCandidates(const ConstraintExpr& c) {
  const std::string& name = c.ref_vars[0];
  const RandVariable& var = variables_.at(name);
  std::vector<int64_t> satisfying;
  std::unordered_map<std::string, int64_t> trial = values_;
  for (int64_t candidate : WithinDomain(StructuredCandidates(var), var)) {
    trial[name] = candidate;
    if (c.eval_fn(trial)) satisfying.push_back(candidate);
  }
  DrawAmong(name, satisfying);
}

static void NarrowBy(RandVariable& dom, ConstraintKind kind, int64_t value) {
  ConstraintExpr bound;
  bound.kind = kind == ConstraintKind::kEqual ? ConstraintKind::kRange : kind;
  bound.lo = value;
  bound.hi = value;
  dom = Narrowed(dom, bound);
}

void ConstraintSolver::NarrowBoundAtValues(const ConstraintExpr& c,
                                           const std::string& name,
                                           RandVariable& dom) const {
  if (c.kind == ConstraintKind::kCustom) {
    if (!c.derive_fn) return;
    if (c.var_name == name) {
      NarrowBy(dom, c.derive_cmp, c.derive_fn(values_));
    } else if (c.co_var_name == name) {
      auto it = values_.find(c.var_name);
      if (it != values_.end())
        NarrowBy(dom, MirrorComparisonKind(c.derive_cmp), it->second);
    }
    return;
  }
  if (c.var_name != name) return;
  if (c.kind == ConstraintKind::kEqual) {
    NarrowBy(dom, ConstraintKind::kEqual, c.lo);
  } else {
    dom = Narrowed(dom, c);
  }
}

static void IntersectMembers(const ConstraintExpr& c,
                             std::vector<int64_t>& members, bool& has_members) {
  if (!has_members) {
    members = c.set_values;
    has_members = true;
    return;
  }
  auto absent = [&c](int64_t v) {
    return std::find(c.set_values.begin(), c.set_values.end(), v) ==
           c.set_values.end();
  };
  members.erase(std::remove_if(members.begin(), members.end(), absent),
                members.end());
}

void ConstraintSolver::NarrowAtValues(const ConstraintExpr& c,
                                      const std::string& name,
                                      RandVariable& dom,
                                      std::vector<int64_t>& members,
                                      bool& has_members) const {
  switch (c.kind) {
    case ConstraintKind::kSoft:
      if (SoftHonored(c))
        NarrowAtValues(*c.inner, name, dom, members, has_members);
      return;
    case ConstraintKind::kImplication:
      if (!c.cond_fn(values_)) return;
      for (const auto& sub : c.sub_constraints)
        NarrowAtValues(sub, name, dom, members, has_members);
      return;
    case ConstraintKind::kForeach: {
      size_t count =
          ClampCountToSize(c.sub_constraints.size(), c.size_var, values_);
      for (size_t i = 0; i < count; ++i)
        NarrowAtValues(c.sub_constraints[i], name, dom, members, has_members);
      return;
    }
    case ConstraintKind::kSetMembership:
      if (c.var_name == name) IntersectMembers(c, members, has_members);
      return;
    default:
      NarrowBoundAtValues(c, name, dom);
      return;
  }
}

void ConstraintSolver::NarrowByActive(const std::string& name,
                                      RandVariable& dom,
                                      std::vector<int64_t>& members,
                                      bool& has_members) const {
  for (const auto& block : blocks_) {
    if (!block.enabled) continue;
    for (const auto& k : block.constraints)
      NarrowAtValues(k, name, dom, members, has_members);
  }
}

void ConstraintSolver::ApplyDerived(const ConstraintExpr& c) {
  const std::string& name =
      RepairMayWrite(c.var_name) ? c.var_name : c.co_var_name;
  if (name.empty() || !RepairMayWrite(name)) return;
  RandVariable dom = variables_.at(name);
  std::vector<int64_t> members;
  bool has_members = false;
  NarrowByActive(name, dom, members, has_members);
  if (dom.DomainIsEmpty()) return;
  if (!has_members) {
    values_[name] = GenerateRandValue(dom);
    return;
  }
  DrawAmong(name, WithinDomain(members, dom));
}

static uint64_t SumElementNeeded(
    const ConstraintExpr& c, const std::string& name,
    const std::unordered_map<std::string, int64_t>& values) {
  uint64_t rest = 0;
  size_t count = ClampCountToSize(c.reduce_vars.size(), c.size_var, values);
  for (size_t i = 0; i < count; ++i) {
    if (c.reduce_vars[i] == name) continue;
    rest += static_cast<uint64_t>(values.at(c.reduce_vars[i]));
  }
  auto target = static_cast<uint64_t>(c.lo);
  if (c.reduce_cmp == ConstraintKind::kLessThan) --target;
  if (c.reduce_cmp == ConstraintKind::kGreaterThan) ++target;
  return target - rest;
}

uint64_t ConstraintSolver::ReductionDistanceWith(const ConstraintExpr& c,
                                                 const std::string& name,
                                                 int64_t candidate) {
  values_[name] = candidate;
  if (EvalConstraint(c)) return 0;
  const int64_t kFold = FoldReduction(c);
  const auto kHigh = static_cast<uint64_t>(std::max(kFold, c.lo));
  return kHigh - static_cast<uint64_t>(std::min(kFold, c.lo));
}

static std::vector<int64_t> RewritingCandidates(const RandVariable& var) {
  static constexpr uint64_t kScanDomain = 4096;
  std::vector<int64_t> out;
  if (var.DomainSize() <= kScanDomain) {
    for (int64_t v = var.min_val;; ++v) {
      out.push_back(v);
      if (v == var.max_val) break;
    }
    return out;
  }
  return WithinDomain(StructuredCandidates(var), var);
}

bool ConstraintSolver::RepairReductionElement(const ConstraintExpr& c,
                                              const std::string& name) {
  const RandVariable& var = variables_.at(name);
  if (!c.reduce_with && c.reduce_op == ArrayReductionOp::kSum) {
    int64_t needed = var.ValueFromBits(SumElementNeeded(c, name, values_));
    if (var.DomainHolds(needed) &&
        ReductionDistanceWith(c, name, needed) == 0) {
      return true;
    }
  }
  std::vector<int64_t> satisfying;
  int64_t nearest = values_[name];
  uint64_t least = UINT64_MAX;
  for (int64_t candidate : RewritingCandidates(var)) {
    uint64_t distance = ReductionDistanceWith(c, name, candidate);
    if (distance == 0) satisfying.push_back(candidate);
    if (distance < least) {
      least = distance;
      nearest = candidate;
    }
  }
  if (satisfying.empty()) {
    values_[name] = nearest;
    return false;
  }
  std::uniform_int_distribution<size_t> pick(0, satisfying.size() - 1);
  values_[name] = satisfying[pick(rng_)];
  return true;
}

void ConstraintSolver::RepairReduction(const ConstraintExpr& c) {
  if (EvalConstraint(c)) return;
  size_t count = ClampCountToSize(c.reduce_vars.size(), c.size_var, values_);
  for (size_t i = 0; i < count; ++i) {
    const std::string& name = c.reduce_vars[i];
    if (RepairMayWrite(name) && RepairReductionElement(c, name)) return;
  }
}

void ConstraintSolver::ApplyCustomRepair(const ConstraintExpr& c) {
  if (c.eval_fn(values_)) return;
  if (c.derive_fn) {
    ApplyDerived(c);
    return;
  }
  if (c.ref_vars.size() == 1 && RepairMayWrite(c.ref_vars[0])) {
    RepairFromCandidates(c);
  }
}

}  // namespace delta
