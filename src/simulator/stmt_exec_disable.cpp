#include <algorithm>
#include <coroutine>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/disable_scope.h"
#include "simulator/eval_function_hier.h"
#include "simulator/exec_task.h"
#include "simulator/procedural_assertion.h"
#include "simulator/process.h"
#include "simulator/process_termination.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/stmt_exec_internal.h"
#include "simulator/stmt_result.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"

namespace delta {

static bool FlushDeferredQueueOfOutermostScope(const std::string& key,
                                               const Process* current,
                                               SimContext& ctx) {
  const auto& procs = ctx.FindOutermostScopeProcesses(key);
  for (auto* proc : procs) {
    FlushProceduralAssertionQueue(*proc);
    if (proc == current) continue;
    proc->deferred_report_generation++;
  }
  return !procs.empty();
}

static std::string_view DisableTargetLabel(const Expr* e) {
  while (e->kind == ExprKind::kMemberAccess) e = e->rhs;
  return e->text;
}

static bool TryUnwindForDisable(Process* proc, std::string_view target,
                                SimContext& ctx) {
  const auto& scopes = proc->saved_named_scopes;
  if (std::find(scopes.begin(), scopes.end(), target) == scopes.end()) {
    return false;
  }
  ParkSlot& park = proc->park;
  if (!park.frame || !park.gate || !park.frame.promise().continuation) {
    return false;
  }
  park.gate->open = false;
  auto frame = park.frame;
  park.frame = {};
  park.gate.reset();
  frame.promise().result = StmtResult::kDisable;
  std::coroutine_handle<> cont = frame.promise().continuation;
  auto* event = ctx.GetScheduler().GetEventPool().Acquire();
  event->callback = [proc, cont, target, &ctx]() {
    if (!proc->active) return;
    ctx.SetCurrentProcess(proc);
    ctx.SetDisableTarget(target);
    cont.resume();
  };
  ctx.GetScheduler().ScheduleEvent(ctx.CurrentTime(), Region::kActive, event);
  return true;
}

static std::vector<std::string> DisabledDefinitionPlaces(const Expr* e,
                                                         SimContext& ctx) {
  std::vector<std::string> places;
  if (e->kind != ExprKind::kMemberAccess) return places;
  const auto kDefinedIn = [&places, &ctx](std::string_view key) {
    const GenBlockSubroutineScope* scope = ctx.FindGenBlockSubroutineScope(key);
    if (scope == nullptr) return false;
    places.push_back(scope->inst_prefix);
    if (!scope->gen_prefixes.empty()) {
      places.back() += scope->gen_prefixes.back();
    }
    return true;
  };
  const std::string kPath = EvaluatedHierarchicalPath(e, ctx, ctx.GetArena());
  const std::string kLocal = ctx.ActiveInstancePrefix() + kPath;
  if (!kDefinedIn(kLocal)) kDefinedIn(kPath);
  if (!places.empty()) return places;
  const std::vector<std::string_view>* definitions =
      ctx.FindForkjoinTask(kLocal);
  if (definitions == nullptr) definitions = ctx.FindForkjoinTask(kPath);
  if (definitions != nullptr) {
    for (std::string_view definition : *definitions) kDefinedIn(definition);
  }
  return places;
}

DisableReach EndDisabledScope(const Stmt* stmt, SimContext& ctx) {
  const std::string_view kTarget = DisableTargetLabel(stmt->expr);
  auto* current = ctx.CurrentProcess();

  auto procs = ctx.FindNamedScopeProcesses(kTarget);
  std::sort(procs.begin(), procs.end());
  procs.erase(std::unique(procs.begin(), procs.end()), procs.end());
  std::string key;
  const std::vector<std::string> kPlaces =
      DisabledDefinitionPlaces(stmt->expr, ctx);
  if (!kPlaces.empty()) {
    std::erase_if(procs, [&kPlaces](const Process* proc) {
      return std::ranges::find(kPlaces, StandingPlace(*proc)) == kPlaces.end();
    });
  } else {
    DisabledScope scope = FindDisabledScope(stmt->expr, procs, ctx);
    key = std::move(scope.key);
    procs = std::move(scope.running);
  }
  bool self_disable = false;

  for (auto* proc : procs) {
    if (proc == current) {
      self_disable = true;
      continue;
    }
    if (TryUnwindForDisable(proc, kTarget, ctx)) continue;

    TerminateProcess(*proc, ctx);
    proc->deferred_report_generation++;
  }

  bool named_a_procedure_scope =
      FlushDeferredQueueOfOutermostScope(key, current, ctx);
  GetGlobalVpiContext().NoteDisabled(stmt, ctx.ActiveInstancePrefix());

  if (self_disable) return DisableReach::kSelfToo;
  return procs.empty() && !named_a_procedure_scope ? DisableReach::kNothing
                                                   : DisableReach::kOthers;
}

StmtResult ExecDisableImpl(const Stmt* stmt, SimContext& ctx) {
  const std::string_view kTarget = DisableTargetLabel(stmt->expr);
  const DisableReach kReach = EndDisabledScope(stmt, ctx);
  if (kReach == DisableReach::kSelfToo) {
    ctx.SetDisableTarget(kTarget);
    return StmtResult::kDisable;
  }

  auto* current = ctx.CurrentProcess();
  if (kReach == DisableReach::kNothing && current) {
    current->cancelled_deferred_labels.insert(std::string(kTarget));
    DisableProceduralAssertion(*current, kTarget);
  }

  return StmtResult::kDone;
}

static void DisableDescendants(Process* proc, SimContext& ctx) {
  for (auto* child : proc->children) {
    TerminateProcess(*child, ctx);
    DisableDescendants(child, ctx);
  }
}

StmtResult ExecDisableForkImpl(SimContext& ctx) {
  auto* proc = ctx.CurrentProcess();
  if (!proc) return StmtResult::kDone;
  DisableDescendants(proc, ctx);
  proc->children.clear();
  return StmtResult::kDone;
}

}  // namespace delta
