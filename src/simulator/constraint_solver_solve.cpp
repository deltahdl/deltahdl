#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <random>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "simulator/constraint_solver.h"
#include "simulator/constraint_solver_internal.h"

namespace delta {

namespace {

constexpr int kRepairFromAttempt = 32;

int SolveGroupDepth(
    const std::string& v,
    const std::unordered_map<std::string, std::vector<std::string>>& succ,
    std::unordered_map<std::string, int>& depth,
    std::unordered_set<std::string>& on_stack) {
  auto cached = depth.find(v);
  if (cached != depth.end()) return cached->second;
  if (on_stack.count(v)) return 0;
  on_stack.insert(v);
  int best = 0;
  auto it = succ.find(v);
  if (it != succ.end()) {
    for (const auto& w : it->second) {
      best = std::max(best, 1 + SolveGroupDepth(w, succ, depth, on_stack));
    }
  }
  on_stack.erase(v);
  depth[v] = best;
  return best;
}

void PriorityCycleDfs(
    const std::string& v,
    const std::unordered_map<std::string, std::vector<std::string>>& succ,
    std::unordered_map<std::string, int>& color, bool& cycle) {
  color[v] = 1;
  auto it = succ.find(v);
  if (it != succ.end()) {
    for (const auto& w : it->second) {
      if (color[w] == 1) {
        cycle = true;
        return;
      }
      if (color[w] == 0) {
        PriorityCycleDfs(w, succ, color, cycle);
        if (cycle) return;
      }
    }
  }
  color[v] = 2;
}

bool RelaxPriorityRanks(
    const std::unordered_map<std::string, std::vector<std::string>>& succ,
    std::unordered_map<std::string, int>& prank) {
  bool changed = false;
  for (const auto& [kH, kLs] : succ) {
    for (const auto& l : kLs) {
      if (prank[l] < prank[kH] + 1) {
        prank[l] = prank[kH] + 1;
        changed = true;
      }
    }
  }
  return changed;
}

std::unordered_map<std::string, int> ComputePriorityRanks(
    const std::vector<std::string>& vars,
    const std::unordered_map<std::string, std::vector<std::string>>& succ) {
  std::unordered_map<std::string, int> prank;
  for (const auto& v : vars) prank[v] = 0;
  while (RelaxPriorityRanks(succ, prank)) {
  }
  return prank;
}

}  // namespace

void SeedInactiveVariables(
    std::unordered_map<std::string, RandVariable>& variables,
    std::unordered_map<std::string, int64_t>& values,
    std::unordered_map<std::string, double>& real_values) {
  for (auto& [kName, var] : variables) {
    if (var.is_real) {
      if (!var.enabled) real_values[kName] = var.real_value;
      continue;
    }
    if (!var.enabled) values[kName] = var.value;
  }
}

namespace {

void DrawRandcVariables(
    std::unordered_map<std::string, RandVariable>& variables,
    std::unordered_map<std::string, int64_t>& values,
    const std::function<int64_t(RandVariable&)>& gen) {
  for (auto& [kName, var] : variables) {
    if (!var.enabled || var.is_real) continue;
    if (var.qualifier != RandQualifier::kRandc) continue;
    values[kName] = gen(var);
  }
}

void DrawGeneralPass(std::unordered_map<std::string, RandVariable>& variables,
                     std::unordered_map<std::string, int64_t>& values,
                     std::unordered_map<std::string, double>& real_values,
                     const std::function<int64_t(RandVariable&)>& gen,
                     const std::function<double(RandVariable&)>& gen_real) {
  for (auto& [kName, var] : variables) {
    if (!var.enabled) continue;
    if (var.is_real) {
      if (real_values.find(kName) == real_values.end())
        real_values[kName] = gen_real(var);
      continue;
    }
    if (values.find(kName) != values.end()) continue;
    values[kName] = gen(var);
  }
}

bool ConstraintReady(const ConstraintExpr& c,
                     const std::unordered_set<std::string>& committed) {
  if (c.ref_vars.empty()) return false;
  for (const auto& v : c.ref_vars) {
    if (!committed.count(v)) return false;
  }
  return true;
}

}  // namespace

void ApplyConcreteConstraint(const ConstraintExpr& c,
                             std::unordered_map<std::string, int64_t>& values,
                             std::mt19937& rng, bool holds_state_value) {
  if (holds_state_value) return;
  if (c.kind == ConstraintKind::kEqual) {
    values[c.var_name] = c.lo;
  } else if (c.kind == ConstraintKind::kSetMembership) {
    if (!c.set_values.empty()) {
      std::uniform_int_distribution<size_t> pick(0, c.set_values.size() - 1);
      values[c.var_name] = c.set_values[pick(rng)];
    }
  }
}

void ConstraintSolver::ApplyDirectConstraints() {
  auto seed = [&](const ConstraintExpr& c) {
    if (SoftSeedApplies(c)) {
      SeedHonoredSoft(*c.inner);
      return;
    }
    auto vit = variables_.find(c.var_name);
    bool randc = vit != variables_.end() && vit->second.enabled &&
                 vit->second.qualifier == RandQualifier::kRandc;
    ApplyConcreteConstraint(c, values_, rng_,
                            HoldsStateValue(c.var_name) || randc);
  };
  for (const auto& block : blocks_) {
    if (!block.enabled) continue;
    for (const auto& c : block.constraints) seed(c);
  }
}

bool ConstraintSolver::Solve() {
  if (DistLacksRandVariable()) return false;

  if (HasRandcInUnique()) return false;
  if (UniqueMembersNotEquivalentType()) return false;

  if (HasFunctionArgPriorityCycle()) return false;

  if (HasEmptyDomain()) return false;

  const std::unordered_map<std::string, int64_t> kPrevValues = values_;
  const std::unordered_map<std::string, double> kPrevRealValues = real_values_;

  ComputeDisabledSoft();

  dropped_soft_.clear();
  guard_error_ = false;
  bool solved = !HonoredBoundsConflict() && SolveIterative();

  if (!solved && !guard_error_) solved = SolveBySoftPriority();

  dropped_soft_.clear();
  disabled_soft_.clear();
  conditional_soft_.clear();

  if (!solved) {
    values_ = kPrevValues;
    real_values_ = kPrevRealValues;
  }

  return solved;
}

void ConstraintSolver::ApplyDistConstraints() {
  for (const auto& block : blocks_) {
    if (!block.enabled) continue;
    for (const auto& c : block.constraints) {
      if (c.kind == ConstraintKind::kDist) {
        if (HoldsStateValue(c.var_name)) continue;
        SeedDist(c);
      }
    }
  }
}

std::vector<std::vector<std::string>> ConstraintSolver::ComputeSolveGroups(
    const std::vector<std::string>& vars) const {
  std::unordered_set<std::string> var_set(vars.begin(), vars.end());
  std::unordered_map<std::string, std::vector<std::string>> succ;
  for (const auto& [kB, kA] : solve_before_edges_) {
    if (var_set.count(kB) && var_set.count(kA)) succ[kB].push_back(kA);
  }
  std::unordered_map<std::string, int> depth;
  int max_depth = 0;
  for (const auto& v : vars) {
    std::unordered_set<std::string> on_stack;
    max_depth = std::max(max_depth, SolveGroupDepth(v, succ, depth, on_stack));
  }
  std::vector<std::vector<std::string>> buckets(max_depth + 1);
  for (const auto& v : vars) buckets[max_depth - depth[v]].push_back(v);
  std::vector<std::vector<std::string>> groups;
  for (auto& g : buckets) {
    if (!g.empty()) groups.push_back(std::move(g));
  }
  return groups;
}

void ConstraintSolver::RepairWithin(const std::vector<std::string>& names) {
  repair_scope_.insert(names.begin(), names.end());
  RepairConstraints();
  repair_scope_.clear();
}

bool ConstraintSolver::SolveOrderedGroups(
    const std::vector<std::vector<std::string>>& groups, size_t idx) {
  if (idx == groups.size()) {
    if (groups.empty()) RepairConstraints();
    return CheckAllConstraints();
  }
  static constexpr int kGroupAttempts = 200;
  const bool kLast = idx + 1 == groups.size();
  for (int attempt = 0; attempt < kGroupAttempts; ++attempt) {
    for (const auto& name : groups[idx])
      values_[name] = GenerateRandValue(variables_.at(name));
    if (kLast && attempt >= kRepairFromAttempt) RepairWithin(groups[idx]);
    if (SolveOrderedGroups(groups, idx + 1)) return true;
    if (guard_error_) return false;
  }
  return false;
}

bool ConstraintSolver::HasFunctionArgPriorityCycle() const {
  std::unordered_map<std::string, std::vector<std::string>> succ;
  std::unordered_set<std::string> nodes;
  for (const auto& [kH, kL] : function_arg_priority_edges_) {
    succ[kH].push_back(kL);
    nodes.insert(kH);
    nodes.insert(kL);
  }
  std::unordered_map<std::string, int> color;
  bool cycle = false;
  for (const auto& v : nodes) {
    if (color[v] == 0) {
      PriorityCycleDfs(v, succ, color, cycle);
      if (cycle) break;
    }
  }
  return cycle;
}

std::vector<std::vector<std::string>> ConstraintSolver::ComputePriorityLayers(
    const std::vector<std::string>& vars) const {
  std::unordered_set<std::string> var_set(vars.begin(), vars.end());
  std::unordered_map<std::string, std::vector<std::string>> succ;
  for (const auto& [kH, kL] : function_arg_priority_edges_) {
    if (var_set.count(kH) && var_set.count(kL)) succ[kH].push_back(kL);
  }
  std::unordered_map<std::string, int> prank = ComputePriorityRanks(vars, succ);
  int max_rank = 0;
  for (const auto& v : vars) max_rank = std::max(max_rank, prank[v]);
  std::vector<std::vector<std::string>> layers(max_rank + 1);
  for (const auto& v : vars) layers[prank[v]].push_back(v);
  std::vector<std::vector<std::string>> out;
  for (auto& g : layers) {
    if (!g.empty()) out.push_back(std::move(g));
  }
  return out;
}

namespace {

bool AllCommittedHardConstraintsHold(
    const std::vector<const ConstraintExpr*>& hard,
    const std::unordered_set<std::string>& committed,
    const std::function<bool(const ConstraintExpr&)>& eval) {
  for (const auto* c : hard) {
    if (!ConstraintReady(*c, committed)) continue;
    if (!eval(*c)) return false;
  }
  return true;
}

bool AllCommittedSoftConstraintsHold(
    const std::vector<const ConstraintExpr*>& soft,
    const std::unordered_set<std::string>& committed,
    const std::function<bool(const ConstraintExpr&)>& eval) {
  for (const auto* c : soft) {
    if (!ConstraintReady(*c, committed)) continue;
    if (!eval(*c->inner)) return false;
  }
  return true;
}

}  // namespace

bool ConstraintSolver::CheckCommittedConstraints(
    const std::unordered_set<std::string>& committed) const {
  std::vector<const ConstraintExpr*> hard;
  std::vector<const ConstraintExpr*> soft;
  CollectConstraints(blocks_, hard, soft);
  auto eval = [this](const ConstraintExpr& c) { return EvalConstraint(c); };
  return AllCommittedHardConstraintsHold(hard, committed, eval) &&
         AllCommittedSoftConstraintsHold(soft, committed, eval);
}

namespace {

std::unordered_set<std::string> CommittedFromValues(
    const std::unordered_map<std::string, int64_t>& values,
    const std::unordered_map<std::string, double>& real_values) {
  std::unordered_set<std::string> committed;
  for (const auto& kv : values) committed.insert(kv.first);
  for (const auto& kv : real_values) committed.insert(kv.first);
  return committed;
}

}  // namespace

void ConstraintSolver::RepairReadyWithin(
    const std::vector<std::string>& names,
    const std::unordered_set<std::string>& committed) {
  std::vector<const ConstraintExpr*> hard;
  std::vector<const ConstraintExpr*> soft;
  CollectConstraints(blocks_, hard, soft);
  repair_scope_.insert(names.begin(), names.end());
  for (const auto* c : hard) {
    if (ConstraintReady(*c, committed)) RepairConstraint(*c);
  }
  repair_scope_.clear();
}

bool ConstraintSolver::DrawPriorityLayer(
    const std::vector<std::string>& layer,
    const std::unordered_set<std::string>& committed) {
  static constexpr int kLayerAttempts = 200;
  std::unordered_set<std::string> with_layer = committed;
  for (const auto& name : layer) with_layer.insert(name);
  for (int attempt = 0; attempt < kLayerAttempts; ++attempt) {
    for (const auto& name : layer)
      values_[name] = GenerateRandValue(variables_.at(name));
    if (attempt >= kRepairFromAttempt) RepairReadyWithin(layer, with_layer);
    if (CheckCommittedConstraints(with_layer)) return true;
  }
  return false;
}

bool ConstraintSolver::SolvePriorityLayers(
    const std::vector<std::vector<std::string>>& layers) {
  std::unordered_set<std::string> committed =
      CommittedFromValues(values_, real_values_);
  for (const auto& layer : layers) {
    if (!DrawPriorityLayer(layer, committed)) return false;
    for (const auto& name : layer) committed.insert(name);
  }
  if (layers.empty()) RepairConstraints();
  return CheckAllConstraints();
}

static void CommitStagedRealVariables(
    std::unordered_map<std::string, RandVariable>& variables,
    std::unordered_map<std::string, double>& real_values,
    const std::function<double(RandVariable&)>& gen_real) {
  for (auto& [kName, var] : variables) {
    if (var.enabled && var.is_real &&
        real_values.find(kName) == real_values.end()) {
      real_values[kName] = gen_real(var);
    }
  }
}

static std::vector<std::string> CollectStagedGeneralVariables(
    const std::unordered_map<std::string, RandVariable>& variables,
    const std::unordered_map<std::string, int64_t>& values) {
  std::vector<std::string> general;
  for (const auto& [kName, kVar] : variables) {
    if (!kVar.enabled || kVar.is_real) continue;
    if (values.find(kName) != values.end()) continue;
    general.push_back(kName);
  }
  return general;
}

struct StagedSolveState {
  std::unordered_map<std::string, RandVariable>& variables;
  std::unordered_map<std::string, double>& real_values;
  const std::unordered_map<std::string, int64_t>& values;
};

static bool RunStagedSolve(
    StagedSolveState state,
    const std::function<double(RandVariable&)>& gen_real,
    const std::function<std::vector<std::vector<std::string>>(
        const std::vector<std::string>&)>& partition,
    const std::function<bool(const std::vector<std::vector<std::string>>&)>&
        solve) {
  CommitStagedRealVariables(state.variables, state.real_values, gen_real);
  std::vector<std::string> general =
      CollectStagedGeneralVariables(state.variables, state.values);
  return solve(partition(general));
}

namespace {

enum class AttemptOutcome : std::uint8_t {
  kSolved,
  kAbort,
  kRetry,
};

AttemptOutcome ResolveAttempt(const std::function<bool()>& pass,
                              const bool& guard_error) {
  if (pass()) return AttemptOutcome::kSolved;
  if (guard_error) return AttemptOutcome::kAbort;
  return AttemptOutcome::kRetry;
}

struct AttemptPasses {
  const std::function<bool()>& priority;
  const std::function<bool()>& ordered;
  const std::function<bool()>& flat;
};

AttemptOutcome RunAttemptPass(bool has_priority_edges, bool has_before_edges,
                              const AttemptPasses& passes,
                              const bool& guard_error) {
  if (has_priority_edges) return ResolveAttempt(passes.priority, guard_error);
  if (has_before_edges) return ResolveAttempt(passes.ordered, guard_error);
  return ResolveAttempt(passes.flat, guard_error);
}

}  // namespace

void ConstraintSolver::SeedAttempt(
    bool repair, const std::unordered_map<std::string, int64_t>& sizes,
    const std::function<int64_t(RandVariable&)>& gen_randc) {
  values_.clear();
  real_values_.clear();
  SeedInactiveVariables(variables_, values_, real_values_);
  ApplyDistConstraints();
  ApplyDirectConstraints();
  if (!repair) SeedSoftBounds();
  HoldArraySizes(sizes);
  DrawRandcVariables(variables_, values_, gen_randc);
  SeedConditionalSofts();
  HoldArraySizes(sizes);
  SeedDecidedRealSets();
  SeedEnumerableVariables(enumerated_);
}

bool ConstraintSolver::FlatPass(
    bool repair, const std::function<int64_t(RandVariable&)>& gen,
    const std::function<double(RandVariable&)>& gen_real) {
  if (repair) DrawPropagated();
  DrawGeneralPass(variables_, values_, real_values_, gen, gen_real);
  if (repair) RepairConstraints();
  return CheckAllConstraints();
}

bool ConstraintSolver::SolveIterative() {
  static constexpr int kMaxAttempts = 500;
  guard_error_ = false;
  auto gen = [this](RandVariable& var) { return GenerateRandValue(var); };
  const std::unordered_map<std::string, int64_t> kSizes =
      DrawArraySizesOnce(gen);
  auto gen_real = [this](RandVariable& var) {
    return GenerateRandRealValue(var);
  };
  std::unordered_map<std::string, int64_t> randc_drawn;
  auto gen_randc = RandcOncePerSolve(randc_drawn);
  enumerated_.clear();
  StagedSolveState state{variables_, real_values_, values_};
  auto priority_pass = [&] {
    return RunStagedSolve(
        state, gen_real,
        [this](const std::vector<std::string>& general) {
          return ComputePriorityLayers(general);
        },
        [&](const std::vector<std::vector<std::string>>& layers) {
          return SolvePriorityLayers(layers);
        });
  };
  auto ordered_pass = [&] {
    return RunStagedSolve(
        state, gen_real,
        [this](const std::vector<std::string>& general) {
          return ComputeSolveGroups(general);
        },
        [&](const std::vector<std::vector<std::string>>& groups) {
          return SolveOrderedGroups(groups, 0);
        });
  };
  bool repair = false;
  auto flat_pass = [&] { return FlatPass(repair, gen, gen_real); };
  for (int attempt = 0; attempt < kMaxAttempts; ++attempt) {
    repair = attempt >= kRepairFromAttempt;
    SeedAttempt(repair, kSizes, gen_randc);
    AttemptPasses passes{priority_pass, ordered_pass, flat_pass};
    AttemptOutcome outcome =
        RunAttemptPass(!function_arg_priority_edges_.empty(),
                       !solve_before_edges_.empty(), passes, guard_error_);
    if (outcome == AttemptOutcome::kSolved) return true;
    if (outcome == AttemptOutcome::kAbort) return false;
    PruneRefusedRandcValues(randc_drawn);
  }
  return false;
}

int64_t ConstraintSolver::GetValue(std::string_view name) const {
  return values_.at(std::string(name));
}

double ConstraintSolver::GetRealValue(std::string_view name) const {
  auto it = real_values_.find(std::string(name));
  return (it != real_values_.end()) ? it->second : 0.0;
}

}  // namespace delta
