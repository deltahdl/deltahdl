#include <cmath>
#include <cstdint>

#include "common/types.h"
#include "simulator/dpi.h"
#include "simulator/dpi_runtime.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_user.h"

namespace delta {

namespace {

const SimContext* RunOfTheForeignCode() {
  const DpiRuntime* runtime = DpiForeignRuntime();
  return runtime == nullptr ? nullptr : runtime->Run();
}

uint64_t CurrentTicks() {
  if (const SimContext* run = RunOfTheForeignCode())
    return run->CurrentTime().ticks;
  s_vpi_time t = {};
  t.type = kVpiSimTime;
  GetGlobalVpiContext().GetTime(nullptr, &t);
  return (static_cast<uint64_t>(t.high) << 32U) | t.low;
}

int32_t TickOrder() {
  const SimContext* run = RunOfTheForeignCode();
  return run != nullptr ? static_cast<int32_t>(run->GlobalPrecision())
                        : GetGlobalVpiContext().SimTimeUnit();
}

const TimeScale* ScaleOfTheSimulation() {
  const SimContext* run = RunOfTheForeignCode();
  return run == nullptr ? nullptr : run->FindScopeTimeScale("$root");
}

}  // namespace

void DpiGetSimTime(bool want_scaled_real, uint32_t* high, uint32_t* low,
                   double* real) {
  if (want_scaled_real) {
    const TimeScale* scale = ScaleOfTheSimulation();
    *real = DpiGetSimTimeScaledTo(
        scale == nullptr ? TickOrder()
                         : EffectiveTimeOrder(scale->unit, scale->magnitude));
    return;
  }
  const uint64_t kTicks = CurrentTicks();
  *high = static_cast<uint32_t>(kTicks >> 32U);
  *low = static_cast<uint32_t>(kTicks);
}

int32_t DpiGetSimTimeUnit() {
  if (const TimeScale* scale = ScaleOfTheSimulation())
    return EffectiveTimeOrder(scale->unit, scale->magnitude);
  return static_cast<int32_t>(GetGlobalVpiContext().Get(vpiTimeUnit, nullptr));
}

int32_t DpiGetSimTimePrecision() {
  if (const TimeScale* scale = ScaleOfTheSimulation())
    return EffectiveTimeOrder(scale->precision, scale->prec_magnitude);
  return static_cast<int32_t>(
      GetGlobalVpiContext().Get(vpiTimePrecision, nullptr));
}

double DpiGetSimTimeScaledTo(int32_t time_unit) {
  return static_cast<double>(CurrentTicks()) *
         std::pow(10.0, static_cast<double>(TickOrder() - time_unit));
}

}  // namespace delta
