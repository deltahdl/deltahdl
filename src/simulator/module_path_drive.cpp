#include <algorithm>
#include <cstdint>
#include <optional>

#include "common/types.h"
#include "simulator/awaiters.h"
#include "simulator/exec_task.h"
#include "simulator/module_path_delay.h"
#include "simulator/module_path_lanes.h"
#include "simulator/net.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign.h"
#include "simulator/stmt_result.h"

namespace delta {

namespace {

class PendingPathValue {
 public:
  explicit PendingPathValue(Net* net) : net_(net) {}
  PendingPathValue(const PendingPathValue&) = delete;
  PendingPathValue& operator=(const PendingPathValue&) = delete;
  PendingPathValue(PendingPathValue&&) = delete;
  PendingPathValue& operator=(PendingPathValue&&) = delete;
  ~PendingPathValue() {
    if (net_ != nullptr) net_->pending_path_value.reset();
  }

  void Hold(const Logic4Vec& v) const {
    if (net_ != nullptr) net_->pending_path_value = v;
  }

 private:
  Net* net_;
};

}  // namespace

ExecTask RunModulePathTransition(const ModulePathDrive& drive,
                                 const Logic4Vec& held,
                                 ModulePathTarget target) {
  SimContext& ctx = drive.ctx;
  const PendingPathValue kPending(ctx.FindNet(drive.output));
  ModulePathLanes lanes(drive, held, held.is_real ? std::nullopt : drive.bits);
  const auto kFollow = [&]() {
    kPending.Hold(target.value);
    target.value = ResizeToWidth(
        target.value, std::max(target.value.width, lanes.ValueWidth()),
        drive.arena);
    lanes.Follow(drive, target);
  };
  kFollow();
  for (;;) {
    const uint64_t kNow = ctx.CurrentTime().ticks;
    if (lanes.Release(kNow) || lanes.Settled()) {
      drive.commit(lanes.Place(target.value, drive.arena));
      if (lanes.Settled()) break;
    } else if (co_await InertialDelayAwaiter{ctx, lanes.NextTicks() - kNow,
                                             drive.sources}) {
      continue;
    }
    target = drive.evaluate();
    kFollow();
  }
  co_return StmtResult::kDone;
}

}  // namespace delta
