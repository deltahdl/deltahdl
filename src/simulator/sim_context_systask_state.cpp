#include <algorithm>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/types.h"
#include "elaborator/design_scope_record.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/variable.h"

namespace delta {

void SimContext::RequestFinish() {
  finish_requested_ = true;
  stop_requested_ = true;
}

void SimContext::SetInteractiveScope(std::string_view name) {
  interactive_scope_ = std::string(name);
}

void SimContext::RegisterDesignScope(DesignScope scope) {
  std::string name = scope.name;
  design_scopes_.emplace(std::move(name), std::move(scope));
}

const DesignScope* SimContext::FindDesignScope(std::string_view name) const {
  auto it = design_scopes_.find(std::string(name));
  return it == design_scopes_.end() ? nullptr : &it->second;
}

bool SimContext::IsHierarchicalScope(std::string_view name) const {
  const DesignScope* scope = FindDesignScope(name);
  return scope != nullptr && IsModuleTaskFunctionOrNamedBlock(scope->kind);
}

std::vector<std::string> SimContext::HierarchicalScopesUnder(
    std::string_view scope, bool recursive) const {
  std::string prefix = std::string(scope) + ".";
  std::vector<std::string> out;
  for (const auto& [kName, kFound] : design_scopes_) {
    if (!IsModuleTaskFunctionOrNamedBlock(kFound.kind) ||
        kName.size() <= prefix.size() ||
        kName.compare(0, prefix.size(), prefix) != 0) {
      continue;
    }
    if (!recursive && kName.find('.', prefix.size()) != std::string::npos) {
      continue;
    }
    out.push_back(kName);
  }
  std::sort(out.begin(), out.end());
  return out;
}

void SimContext::RegisterScopeVariables(std::string_view scope,
                                        ScopeVariableSet set) {
  scope_variables_[std::string(scope)] = std::move(set);
}

const ScopeVariableSet* SimContext::ScopeVariables(
    std::string_view scope) const {
  auto it = scope_variables_.find(std::string(scope));
  return it == scope_variables_.end() ? nullptr : &it->second;
}

void SimContext::SetTimeFormat(const TimeFormatSpec& spec) {
  time_format_ = spec;
  time_format_explicit_ = true;
}

void SimContext::SetCurrentScopeName(std::string_view name) {
  current_scope_name_ = std::string(name);
}

void SimContext::SetScopeTimeScale(std::string_view name, const TimeScale& ts) {
  scope_timescales_[std::string(name)] = ts;
}

const TimeScale* SimContext::FindScopeTimeScale(std::string_view name) const {
  auto it = scope_timescales_.find(std::string(name));
  return it == scope_timescales_.end() ? nullptr : &it->second;
}

void SimContext::SetActiveMonitor(const Expr* call) {
  active_monitor_ = call;
  ++monitor_generation_;
}

void SimContext::SetMonitorDisplayPending(bool pending) {
  monitor_display_pending_ = pending;
}

void SimContext::SetMonitorLastValue(Variable* var, const Logic4Vec& value) {
  monitor_last_values_[var] = value;
}

}  // namespace delta
