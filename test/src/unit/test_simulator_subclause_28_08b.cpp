#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/scheduler.h"
#include "simulator/switch_network.h"

using namespace delta;

namespace {

TEST(SwitchProcessingSchedulingSim, TransistorSourceElements) {
  Arena arena;
  Scheduler sched(arena);

  enum class TranType : std::uint8_t {
    kTran,
    kTranif0,
    kTranif1,
    kRtran,
    kRtranif0,
    kRtranif1
  };
  std::vector<TranType> transistors = {
      TranType::kTran,  TranType::kTranif0,  TranType::kTranif1,
      TranType::kRtran, TranType::kRtranif0, TranType::kRtranif1};

  int resolved_count = 0;

  auto* eval = sched.GetEventPool().Acquire();
  eval->kind = EventKind::kEvaluation;
  eval->callback = [&]() {
    for (auto type : transistors) {
      (void)type;
      auto* update = sched.GetEventPool().Acquire();
      update->kind = EventKind::kUpdate;
      update->callback = [&]() { ++resolved_count; };
      sched.ScheduleEvent(sched.CurrentTime(), Region::kActive, update);
    }
  };
  sched.ScheduleEvent({0}, Region::kActive, eval);

  sched.Run();

  EXPECT_EQ(resolved_count, 6);
}

TEST(BidirSwitchControlDelay, TwoDelaysFirstIsTurnOn) {
  BidirSwitchDelaySpec spec{true, true, 10, 20};
  EXPECT_EQ(BidirSwitchTurnOnDelay(spec), 10u);
}

TEST(BidirSwitchControlDelay, TwoDelaysSecondIsTurnOff) {
  BidirSwitchDelaySpec spec{true, true, 10, 20};
  EXPECT_EQ(BidirSwitchTurnOffDelay(spec), 20u);
}

TEST(BidirSwitchControlDelay, OneDelayAppliesToBothEdges) {
  BidirSwitchDelaySpec spec{true, false, 7, 0};
  EXPECT_EQ(BidirSwitchTurnOnDelay(spec), 7u);
  EXPECT_EQ(BidirSwitchTurnOffDelay(spec), 7u);
}

TEST(BidirSwitchControlDelay, NoDelayMeansNoControlDelay) {
  BidirSwitchDelaySpec spec{};
  EXPECT_EQ(BidirSwitchTurnOnDelay(spec), 0u);
  EXPECT_EQ(BidirSwitchTurnOffDelay(spec), 0u);
  EXPECT_EQ(BidirSwitchBuiltinControlXZDelay(spec), 0u);
}

TEST(BidirSwitchControlDelay, BuiltinXZTakesSmallerOfTwoDelays) {
  EXPECT_EQ(BidirSwitchBuiltinControlXZDelay({true, true, 10, 20}), 10u);
  EXPECT_EQ(BidirSwitchBuiltinControlXZDelay({true, true, 20, 10}), 10u);
}

TEST(BidirSwitchControlDelay, BuiltinXZWithOneDelayUsesIt) {
  EXPECT_EQ(BidirSwitchBuiltinControlXZDelay({true, false, 5, 0}), 5u);
}

}  // namespace
