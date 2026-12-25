#pragma once

#include <memory>

namespace delta {

class SimContext;
struct Process;

void CopyScopeOf(const Process* proc, Process& copy, const SimContext& ctx);

std::shared_ptr<Process> SnapshotCallingProcess(SimContext& ctx);

std::shared_ptr<Process> LastingCaller(SimContext& ctx);

class CallerStandIn {
 public:
  CallerStandIn(Process* caller, SimContext& ctx);
  ~CallerStandIn();
  CallerStandIn(const CallerStandIn&) = delete;
  CallerStandIn& operator=(const CallerStandIn&) = delete;

 private:
  SimContext& ctx_;
  Process* displaced_;
};

}  // namespace delta
