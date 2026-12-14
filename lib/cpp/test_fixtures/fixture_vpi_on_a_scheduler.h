#pragma once

#include <gtest/gtest.h>

#include <cstdint>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/scheduler.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"

namespace delta {

class VpiOnAScheduler : public ::testing::Test {
 protected:
  void SetUp() override { vpi_ctx_.SetScheduler(&scheduler_); }

  void AdvanceTo(uint64_t t) {
    auto* ev = scheduler_.GetEventPool().Acquire();
    ev->callback = []() {};
    scheduler_.ScheduleEvent(SimTime{t}, Region::kActive, ev);
    scheduler_.Run();
  }

  Arena arena_;
  Scheduler scheduler_{arena_};
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

}  // namespace delta
