#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/scheduler.h"

using namespace delta;

namespace {

TEST(EventPool, AcquireCreatesNew) {
  Arena arena;
  EventPool pool(arena);
  Event* ev = pool.Acquire();
  ASSERT_NE(ev, nullptr);
  EXPECT_EQ(ev->kind, EventKind::kEvaluation);
  EXPECT_EQ(ev->target, nullptr);
  EXPECT_EQ(ev->next, nullptr);
}

TEST(EventPool, FreeCount) {
  Arena arena;
  EventPool pool(arena);
  EXPECT_EQ(pool.FreeCount(), 0);

  Event* ev1 = pool.Acquire();
  Event* ev2 = pool.Acquire();
  pool.Release(ev1);
  pool.Release(ev2);
  EXPECT_EQ(pool.FreeCount(), 2);

  pool.Acquire();
  EXPECT_EQ(pool.FreeCount(), 1);
}

TEST(Scheduler, EventPoolIntegration) {
  Arena arena;
  Scheduler sched(arena);
  auto& pool = sched.GetEventPool();
  EXPECT_EQ(pool.FreeCount(), 0);

  auto* ev = pool.Acquire();
  bool ran = false;
  ev->callback = [&ran]() { ran = true; };
  sched.ScheduleEvent({0}, Region::kActive, ev);

  sched.Run();
  EXPECT_TRUE(ran);

  EXPECT_EQ(pool.FreeCount(), 1);
}

TEST(EventPool, ReleaseAndReuse) {
  Arena arena;
  EventPool pool(arena);
  Event* ev = pool.Acquire();
  ev->callback = []() {};
  ev->target = reinterpret_cast<void*>(0x1234);
  pool.Release(ev);
  EXPECT_EQ(pool.FreeCount(), 1);

  Event* reused = pool.Acquire();
  EXPECT_EQ(reused, ev);
  EXPECT_EQ(reused->target, nullptr);
  EXPECT_EQ(pool.FreeCount(), 0);
}

TEST(DesignBuildingBlockParsing, SimTimeOperations) {
  SimTime t0{0};
  SimTime t1{1000};
  SimTime t2{1000};
  EXPECT_EQ(t0.ticks, 0u);
  EXPECT_EQ(t1.ticks, 1000u);
  EXPECT_TRUE(t0 < t1);
  EXPECT_TRUE(t1 == t2);
  SimTime t3 = t0 + t1;
  EXPECT_EQ(t3.ticks, 1000u);
}

}  // namespace
