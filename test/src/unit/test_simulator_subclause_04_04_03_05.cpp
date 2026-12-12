#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "helpers_scheduler_event.h"
#include "simulator/scheduler.h"
#include "simulator/variable.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

using namespace delta;

TEST(PliPreObservedSim, PreObservedCanReadValues) {
  VerifyRegionCanReadActiveValue(Region::kPreObserved);
}

TEST(PliPreObservedSim, PreObservedReadsAfterActiveRegionSetStabilized) {
  Arena arena;
  Scheduler sched(arena);
  int value = 0;
  int sampled = -1;

  auto* active = sched.GetEventPool().Acquire();
  active->callback = [&]() { value = 10; };
  sched.ScheduleEvent({0}, Region::kActive, active);

  auto* post_nba = sched.GetEventPool().Acquire();
  post_nba->callback = [&]() { value = 77; };
  sched.ScheduleEvent({0}, Region::kPostNBA, post_nba);

  auto* ev = sched.GetEventPool().Acquire();
  ev->callback = [&]() { sampled = value; };
  sched.ScheduleEvent({0}, Region::kPreObserved, ev);

  sched.Run();
  EXPECT_EQ(sampled, 77);
}

TEST(PliPreObservedSim, PreObservedExecutesAfterPostNBABeforeObserved) {
  VerifyThreeRegionOrder({Region::kPostNBA, "post_nba"},
                         {Region::kPreObserved, "pre_observed"},
                         {Region::kObserved, "observed"});
}

TEST(PliPreObservedSim, PreObservedExecutesAfterEntireActiveRegionSet) {
  Arena arena;
  Scheduler sched(arena);
  std::vector<std::string> order;

  ScheduleLabeled(sched, Region::kPreObserved, "pre_observed", order);
  ScheduleLabeled(sched, Region::kPostNBA, "post_nba", order);
  ScheduleLabeled(sched, Region::kNBA, "nba", order);
  ScheduleLabeled(sched, Region::kActive, "active", order);

  sched.Run();
  ASSERT_EQ(order.size(), 4u);
  EXPECT_EQ(order[0], "active");
  EXPECT_EQ(order[1], "nba");
  EXPECT_EQ(order[2], "post_nba");
  EXPECT_EQ(order[3], "pre_observed");
}

TEST(PliPreObservedSim, PreObservedRegionHoldsMultiplePLICallbacks) {
  Arena arena;
  Scheduler sched(arena);
  int count = 0;

  for (int i = 0; i < 5; ++i) {
    auto* ev = sched.GetEventPool().Acquire();
    ev->callback = [&]() { count++; };
    sched.ScheduleEvent({0}, Region::kPreObserved, ev);
  }

  sched.Run();
  EXPECT_EQ(count, 5);
}

TEST(PliPreObservedSim, PreObservedEventsAcrossMultipleTimeSlots) {
  Arena arena;
  Scheduler sched(arena);
  std::vector<uint64_t> times;

  for (uint64_t t = 0; t < 3; ++t) {
    auto* ev = sched.GetEventPool().Acquire();
    ev->callback = [&times, &sched]() {
      times.push_back(sched.CurrentTime().ticks);
    };
    sched.ScheduleEvent({t}, Region::kPreObserved, ev);
  }

  sched.Run();
  ASSERT_EQ(times.size(), 3u);
  EXPECT_EQ(times[0], 0u);
  EXPECT_EQ(times[1], 1u);
  EXPECT_EQ(times[2], 2u);
}

TEST(PliPreObservedSim, PreObservedReadsFullyStabilizedActiveSetState) {
  Arena arena;
  Scheduler sched(arena);
  int value = 0;
  int sampled = -1;

  auto set_final = [&]() { value = 99; };
  auto schedule_reentry = [&]() {
    auto* active2 = sched.GetEventPool().Acquire();
    active2->callback = set_final;
    sched.ScheduleEvent({0}, Region::kActive, active2);
  };

  auto* active = sched.GetEventPool().Acquire();
  active->callback = [&]() {
    if (value == 0) {
      value = 1;
      auto* inactive = sched.GetEventPool().Acquire();
      inactive->callback = schedule_reentry;
      sched.ScheduleEvent({0}, Region::kInactive, inactive);
    }
  };
  sched.ScheduleEvent({0}, Region::kActive, active);

  auto* pre_obs = sched.GetEventPool().Acquire();
  pre_obs->callback = [&]() { sampled = value; };
  sched.ScheduleEvent({0}, Region::kPreObserved, pre_obs);

  sched.Run();
  EXPECT_EQ(sampled, 99);
}

TEST(PliPreObservedSim, FutureScheduleFromPreObservedIsNotFlagged) {
  Arena arena;
  Scheduler sched(arena);
  std::vector<uint64_t> ran_at;

  auto* pre_obs = sched.GetEventPool().Acquire();
  pre_obs->callback = [&]() {
    auto* future = sched.GetEventPool().Acquire();
    future->callback = [&]() { ran_at.push_back(sched.CurrentTime().ticks); };
    sched.ScheduleEvent({1}, Region::kActive, future);
  };
  sched.ScheduleEvent({0}, Region::kPreObserved, pre_obs);

  sched.Run();
  EXPECT_EQ(ran_at, std::vector<uint64_t>{1});
}

TEST(PliPreObservedSim, VpiPutValueFromPostNbaIsNotFlaggedAgainstPreObserved) {
  Arena arena;
  Scheduler sched(arena);
  VpiContext vpi;
  vpi.SetScheduler(&sched);

  Logic4Word storage{};
  Variable var{};
  VpiObject obj = IntegerVarObject(var, storage);

  auto* post_nba = sched.GetEventPool().Acquire();
  post_nba->callback = [&]() {
    s_vpi_value value{};
    value.format = kVpiIntVal;
    value.value.integer = 7;
    vpi.PutValue(&obj, &value, nullptr, 0);
  };
  sched.ScheduleEvent({0}, Region::kPostNBA, post_nba);

  sched.Run();
  EXPECT_EQ(var.value.words[0].aval, 7u);
}
