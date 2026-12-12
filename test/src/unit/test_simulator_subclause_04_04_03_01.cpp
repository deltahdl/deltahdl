#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/scheduler.h"

using namespace delta;

TEST(PliPreponedSim, PreponedAccessesDataBeforeAnyStateChange) {
  Arena arena;
  Scheduler sched(arena);
  int value = 42;
  int sampled_in_preponed = -1;

  auto* active = sched.GetEventPool().Acquire();
  active->callback = [&]() { value = 100; };
  sched.ScheduleEvent({0}, Region::kActive, active);

  auto* preponed = sched.GetEventPool().Acquire();
  preponed->callback = [&]() { sampled_in_preponed = value; };
  sched.ScheduleEvent({0}, Region::kPreponed, preponed);

  sched.Run();
  EXPECT_EQ(sampled_in_preponed, 42);
}

TEST(PliPreponedSim, PreponedExecutesBeforePreActive) {
  Arena arena;
  Scheduler sched(arena);
  std::vector<std::string> order;

  auto* pre_active = sched.GetEventPool().Acquire();
  pre_active->callback = [&]() { order.push_back("pre_active"); };
  sched.ScheduleEvent({0}, Region::kPreActive, pre_active);

  auto* preponed = sched.GetEventPool().Acquire();
  preponed->callback = [&]() { order.push_back("preponed"); };
  sched.ScheduleEvent({0}, Region::kPreponed, preponed);

  sched.Run();
  ASSERT_EQ(order.size(), 2u);
  EXPECT_EQ(order[0], "preponed");
  EXPECT_EQ(order[1], "pre_active");
}

TEST(PliPreponedSim, PreponedEventsAcrossMultipleTimeSlots) {
  Arena arena;
  Scheduler sched(arena);
  std::vector<uint64_t> times;

  for (uint64_t t = 0; t < 3; ++t) {
    auto* ev = sched.GetEventPool().Acquire();
    ev->callback = [&times, &sched]() {
      times.push_back(sched.CurrentTime().ticks);
    };
    sched.ScheduleEvent({t}, Region::kPreponed, ev);
  }

  sched.Run();
  ASSERT_EQ(times.size(), 3u);
  EXPECT_EQ(times[0], 0u);
  EXPECT_EQ(times[1], 1u);
  EXPECT_EQ(times[2], 2u);
}

TEST(PliPreponedSim, LegalSchedulesFromPreponedAreNotFlagged) {
  Arena arena;
  Scheduler sched(arena);
  std::vector<uint64_t> ran_at;

  auto* preponed = sched.GetEventPool().Acquire();
  preponed->callback = [&]() {
    auto* future = sched.GetEventPool().Acquire();
    future->callback = [&]() { ran_at.push_back(sched.CurrentTime().ticks); };
    sched.ScheduleEvent({1}, Region::kActive, future);
  };
  sched.ScheduleEvent({0}, Region::kPreponed, preponed);

  sched.Run();
  EXPECT_EQ(ran_at, std::vector<uint64_t>{1});
}

TEST(PliPreponedSim, CurrentRegionIsPreponedDuringPreponedCallback) {
  Arena arena;
  Scheduler sched(arena);
  Region observed = Region::kCOUNT;

  auto* preponed = sched.GetEventPool().Acquire();
  preponed->callback = [&]() { observed = sched.CurrentRegion(); };
  sched.ScheduleEvent({0}, Region::kPreponed, preponed);

  sched.Run();
  EXPECT_EQ(observed, Region::kPreponed);
}

TEST(PliPreponedSim, ScheduleIntoSamePreponedRegionAtCurrentTimeIsNotFlagged) {
  Arena arena;
  Scheduler sched(arena);
  bool inner_ran = false;

  auto* preponed = sched.GetEventPool().Acquire();
  preponed->callback = [&]() {
    auto* inner = sched.GetEventPool().Acquire();
    inner->callback = [&]() { inner_ran = true; };
    sched.ScheduleEvent(sched.CurrentTime(), Region::kPreponed, inner);
  };
  sched.ScheduleEvent({0}, Region::kPreponed, preponed);

  sched.Run();
  EXPECT_TRUE(inner_ran);
}
