#include "simulator/deferred_caller.h"

#include <memory>

#include "simulator/process.h"
#include "simulator/sim_context.h"

namespace delta {

static std::shared_ptr<Process> CopyOfCaller(SimContext& ctx,
                                             bool outlives_frames) {
  Process* proc = ctx.CurrentProcess();
  if (proc == nullptr) return nullptr;
  auto snap = std::make_shared<Process>();
  snap->stand_in = true;
  snap->stands_for = ctx.CallingProcess();
  snap->outlives_frames = outlives_frames;
  snap->kind = proc->kind;
  snap->inst_prefix = proc->inst_prefix;
  snap->gen_prefixes = proc->gen_prefixes;
  snap->gen_block_name = proc->gen_block_name;
  snap->frame_owners = proc->frame_owners;
  snap->spawned_in_named_scopes = proc->spawned_in_named_scopes;
  snap->saved_named_scopes = ctx.ActiveNamedScopes();
  ctx.CopyCarriedStacksTo(*snap);
  return snap;
}

std::shared_ptr<Process> SnapshotCallingProcess(SimContext& ctx) {
  return CopyOfCaller(ctx, false);
}

std::shared_ptr<Process> LastingCaller(SimContext& ctx) {
  return CopyOfCaller(ctx, true);
}

CallerStandIn::CallerStandIn(Process* caller, SimContext& ctx)
    : ctx_(ctx), displaced_(ctx.CurrentProcess()) {
  ctx_.SwitchScopesTo(caller);
}

CallerStandIn::~CallerStandIn() { ctx_.SwitchScopesTo(displaced_); }

}  // namespace delta
