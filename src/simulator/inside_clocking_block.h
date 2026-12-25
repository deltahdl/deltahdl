#pragma once

#include "simulator/clocking.h"
#include "simulator/deferred_caller.h"
#include "simulator/instance_prefix_override.h"
#include "simulator/sim_context.h"

namespace delta {

class InsideClockingBlock {
 public:
  InsideClockingBlock(const ClockingBlock& block, SimContext& ctx)
      : prefix_(ctx.InstancePrefixOverride(), block.inst_prefix),
        scope_(block.scope.get(), ctx) {}

 private:
  InstancePrefixOverride prefix_;
  CallerStandIn scope_;
};

}  // namespace delta
