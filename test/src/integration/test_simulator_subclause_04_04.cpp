#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/scheduler.h"

using namespace delta;

TEST(StratifiedEventSchedulerSimDeathTest,
     SchedulingAtPastTimeAbortsToPreventBackwardsInTime) {
  EXPECT_DEATH(
      {
        Arena arena;
        Scheduler sched(arena);
        auto* future = sched.GetEventPool().Acquire();
        future->callback = [&]() {
          auto* past = sched.GetEventPool().Acquire();
          past->callback = []() {};
          sched.ScheduleEvent({50}, Region::kActive, past);
        };
        sched.ScheduleEvent({100}, Region::kActive, future);
        sched.Run();
      },
      "backwards-in-time");
}
