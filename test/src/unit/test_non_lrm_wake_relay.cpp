#include <gtest/gtest.h>

#include <memory>
#include <string>

#include "common/types.h"
#include "fixture_simulator.h"
#include "simulator/exec_task.h"
#include "simulator/lowerer.h"
#include "simulator/process.h"

using namespace delta;

namespace {

std::weak_ptr<WakeGate> GateOfBlockBAfterTheRun(const std::string& source) {
  std::weak_ptr<WakeGate> gate;
  SimFixture f;
  auto* design = ElaborateSrc(source, f);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  auto* event = f.scheduler.GetEventPool().Acquire();
  event->callback = [&gate, &f]() {
    gate = f.ctx.FindNamedScopeProcesses("b").at(0)->park.gate;
  };
  f.scheduler.ScheduleEvent(SimTime{1}, Region::kActive, event);
  f.scheduler.Run();
  EXPECT_FALSE(gate.expired());
  EXPECT_FALSE(f.has_errors);
  return gate;
}

TEST(WakeRelay, OfAProcessStillWaitingForADelayIsFreedWithTheRun) {
  EXPECT_TRUE(GateOfBlockBAfterTheRun(R"(module t;
  initial begin : b
    #10;
  end
  initial #2 $finish(0);
endmodule
)")
                  .expired());
}

TEST(WakeRelay, OfAProcessStillWaitingForAnEventIsFreedWithTheRun) {
  EXPECT_TRUE(GateOfBlockBAfterTheRun(R"(module t;
  event never;
  initial begin : b
    @never;
  end
endmodule
)")
                  .expired());
}

TEST(WakeRelay, OfABlockDisabledWhileItWaitsIsFreedWithTheRun) {
  EXPECT_TRUE(GateOfBlockBAfterTheRun(R"(module t;
  event never;
  initial begin : b
    @never;
  end
  initial #2 disable b;
endmodule
)")
                  .expired());
}

}  // namespace
