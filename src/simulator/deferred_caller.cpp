#include "simulator/deferred_caller.h"

#include <memory>

#include "simulator/process.h"
#include "simulator/sim_context.h"

namespace delta {

void CopyScopeOf(const Process* proc, Process& copy, const SimContext& ctx) {
  ctx.CopyCarriedStacksTo(copy);
  if (proc == nullptr) return;
  copy.program_block_id = proc->program_block_id;
  copy.inst_prefix = proc->inst_prefix;
  copy.gen_prefixes = proc->gen_prefixes;
  copy.gen_block_name = proc->gen_block_name;
  copy.frame_owners = proc->frame_owners;
  copy.spawned_in_named_scopes = proc->spawned_in_named_scopes;
}

static std::shared_ptr<Process> CopyOfCaller(SimContext& ctx,
                                             bool outlives_frames) {
  auto snap = std::make_shared<Process>();
  snap->stand_in = true;
  snap->stands_for = ctx.CallingProcess();
  snap->outlives_frames = outlives_frames;
  snap->saved_named_scopes = ctx.ActiveNamedScopes();
  CopyScopeOf(ctx.CurrentProcess(), *snap, ctx);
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
