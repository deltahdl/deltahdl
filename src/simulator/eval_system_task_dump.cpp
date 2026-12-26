#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/component_names.h"
#include "simulator/deferred_caller.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/evaluation.h"
#include "simulator/file_monitor.h"
#include "simulator/monitor_member_watch.h"
#include "simulator/process.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign.h"
#include "simulator/vcd_dump_state.h"
#include "simulator/vcd_writer.h"
#include "simulator/virtual_interface_path.h"
#include "simulator/vpi_expr_decompile.h"

namespace delta {

bool IsMonitorTask(std::string_view name) {
  return name == "$monitor" || name == "$monitorb" || name == "$monitoro" ||
         name == "$monitorh";
}

static void CollectMonitorSignals(const Expr* e, Arena& arena,
                                  std::vector<std::string_view>& out) {
  if (e == nullptr) return;
  if (e->kind == ExprKind::kIdentifier) {
    out.push_back(e->text);
    return;
  }
  if (e->kind == ExprKind::kMemberAccess && e->is_scope_resolution) {
    auto* scoped = arena.Create<std::string>();
    BuildLhsName(e, *scoped);
    out.push_back(*scoped);
  }
  CollectMonitorSignals(e->lhs, arena, out);
  CollectMonitorSignals(e->rhs, arena, out);
  CollectMonitorSignals(e->condition, arena, out);
  CollectMonitorSignals(e->true_expr, arena, out);
  CollectMonitorSignals(e->false_expr, arena, out);
  CollectMonitorSignals(e->base, arena, out);
  CollectMonitorSignals(e->index, arena, out);
  CollectMonitorSignals(e->index_end, arena, out);
  for (auto* a : e->args) CollectMonitorSignals(a, arena, out);
  for (auto* el : e->elements) CollectMonitorSignals(el, arena, out);
}

static Logic4Vec CloneLogic4Vec(const Logic4Vec& v, Arena& arena) {
  Logic4Vec copy = MakeLogic4Vec(arena, v.width);
  copy.is_signed = v.is_signed;
  uint32_t n = std::min(copy.nwords, v.nwords);
  for (uint32_t i = 0; i < n; ++i) copy.words[i] = v.words[i];
  return copy;
}

static bool SameBits(const Logic4Vec& a, const Logic4Vec& b) {
  if (a.nwords != b.nwords) return false;
  for (uint32_t i = 0; i < a.nwords; ++i) {
    if (a.words[i].aval != b.words[i].aval ||
        a.words[i].bval != b.words[i].bval)
      return false;
  }
  return true;
}

static void ScheduleMonitorDisplay(SimContext& ctx, Arena& arena) {
  if (ctx.MonitorDisplayPending()) return;
  ctx.SetMonitorDisplayPending(true);
  auto* event = ctx.GetScheduler().GetEventPool().Acquire();
  event->callback = [&ctx, &arena]() {
    ctx.SetMonitorDisplayPending(false);
    const Expr* monitor = ctx.ActiveMonitor();
    if (monitor == nullptr || !ctx.MonitorEnabled()) return;
    Process* caller = ctx.MonitorCaller();
    CallerStandIn stand_in(caller, ctx);
    ctx.SetDeferredBindingScope(caller->inst_prefix);
    ExecDisplayWrite(monitor, ctx, arena);
    ctx.SetDeferredBindingScope(std::nullopt);
    ctx.Out() << "\n";
  };
  ctx.GetScheduler().ScheduleEvent(ctx.CurrentTime(), Region::kPostponed,
                                   event);
}

static void AddMonitorWatcher(Variable* var, SimContext& ctx, Arena& arena,
                              uint64_t generation) {
  var->AddWatcher([var, &ctx, &arena, generation]() -> bool {
    if (generation != ctx.MonitorGeneration()) return true;
    const Logic4Vec* last = ctx.MonitorLastValue(var);
    if (SameBits(*last, var->value)) return false;
    ctx.SetMonitorLastValue(var, CloneLogic4Vec(var->value, arena));
    if (ctx.MonitorEnabled()) ScheduleMonitorDisplay(ctx, arena);
    return false;
  });
}

Logic4Vec EvalMonitor(const Expr* expr, SimContext& ctx, Arena& arena) {
  ctx.SetActiveMonitor(expr);
  ctx.SetMonitorCaller(SnapshotCallingProcess(ctx));
  expr = WithArgumentsNamed(expr, Naming::kAhead, ctx, arena);
  std::vector<std::string_view> names;
  for (auto* arg : expr->args) CollectMonitorSignals(arg, arena, names);
  uint64_t generation = ctx.MonitorGeneration();
  for (auto name : names) {
    Variable* var = ctx.FindVariable(name);
    if (var == nullptr) continue;
    ctx.SetMonitorLastValue(var, CloneLogic4Vec(var->value, arena));
    AddMonitorWatcher(var, ctx, arena, generation);
  }
  for (auto* arg : expr->args) {
    WatchClassMembersRead(arg, ctx, [&ctx, &arena, generation]() {
      if (generation != ctx.MonitorGeneration()) return true;
      if (ctx.MonitorEnabled()) ScheduleMonitorDisplay(ctx, arena);
      return false;
    });
  }
  if (ctx.MonitorEnabled()) ScheduleMonitorDisplay(ctx, arena);
  return MakeLogic4VecVal(arena, 1, 0);
}

static void ScheduleFileMonitorWrite(FileMonitor* monitor, SimContext& ctx,
                                     Arena& arena) {
  if (monitor->write_pending) return;
  monitor->write_pending = true;
  auto* event = ctx.GetScheduler().GetEventPool().Acquire();
  event->callback = [monitor, &ctx, &arena]() {
    monitor->write_pending = false;
    if (!monitor->cancelled) {
      CallerStandIn stand_in(monitor->caller.get(), ctx);
      ctx.SetDeferredBindingScope(monitor->scope);
      WriteFileOutputTask(monitor->call, monitor->descriptor,
                          monitor->task_name, ctx, arena);
      ctx.SetDeferredBindingScope(std::nullopt);
    }
    if (monitor->one_shot) {
      auto& all = ctx.FileMonitors();
      std::erase_if(all, [monitor](const std::unique_ptr<FileMonitor>& m) {
        return m.get() == monitor;
      });
    }
  };
  ctx.GetScheduler().ScheduleEvent(ctx.CurrentTime(), Region::kPostponed,
                                   event);
}

static void AddFileMonitorWatcher(Variable* var, FileMonitor* monitor,
                                  SimContext& ctx, Arena& arena) {
  var->AddWatcher([var, monitor, &ctx, &arena]() -> bool {
    if (monitor->cancelled) return true;
    Logic4Vec& last = monitor->last_values[var];
    if (SameBits(last, var->value)) return false;
    last = CloneLogic4Vec(var->value, arena);
    ScheduleFileMonitorWrite(monitor, ctx, arena);
    return false;
  });
}

static FileMonitor* AddFileMonitor(const Expr* expr, uint32_t descriptor,
                                   std::string_view name, SimContext& ctx) {
  auto owned = std::make_unique<FileMonitor>();
  FileMonitor* monitor = owned.get();
  monitor->call = expr;
  monitor->task_name = std::string(name);
  monitor->descriptor = descriptor;
  monitor->caller = SnapshotCallingProcess(ctx);
  monitor->scope = monitor->caller->inst_prefix;
  ctx.FileMonitors().push_back(std::move(owned));
  return monitor;
}

Logic4Vec EvalFstrobe(const Expr* expr, uint32_t descriptor,
                      std::string_view name, SimContext& ctx, Arena& arena) {
  FileMonitor* strobe = AddFileMonitor(expr, descriptor, name, ctx);
  strobe->one_shot = true;
  ScheduleFileMonitorWrite(strobe, ctx, arena);
  return MakeLogic4VecVal(arena, 1, 0);
}

Logic4Vec EvalFmonitor(const Expr* expr, uint32_t descriptor,
                       std::string_view name, SimContext& ctx, Arena& arena) {
  FileMonitor* monitor = AddFileMonitor(expr, descriptor, name, ctx);
  expr = WithArgumentsNamed(expr, Naming::kAhead, ctx, arena);
  std::vector<std::string_view> names;
  for (size_t i = 1; i < expr->args.size(); ++i)
    CollectMonitorSignals(expr->args[i], arena, names);
  for (auto var_name : names) {
    Variable* var = ctx.FindVariable(var_name);
    if (var == nullptr || monitor->last_values.count(var) != 0) continue;
    monitor->last_values[var] = CloneLogic4Vec(var->value, arena);
    AddFileMonitorWatcher(var, monitor, ctx, arena);
  }
  for (size_t i = 1; i < expr->args.size(); ++i) {
    WatchClassMembersRead(expr->args[i], ctx, [monitor, &ctx, &arena]() {
      if (monitor->cancelled) return true;
      ScheduleFileMonitorWrite(monitor, ctx, arena);
      return false;
    });
  }
  ScheduleFileMonitorWrite(monitor, ctx, arena);
  return MakeLogic4VecVal(arena, 1, 0);
}

Logic4Vec EvalMonitorFlag(SimContext& ctx, Arena& arena,
                          std::string_view name) {
  if (name == "$monitoroff") {
    ctx.SetMonitorEnabled(false);
  } else {
    ctx.SetMonitorEnabled(true);
    ScheduleMonitorDisplay(ctx, arena);
  }
  return MakeLogic4VecVal(arena, 1, 0);
}

static void CheckDumpportsFileWritable(const std::string& name, SimContext& ctx,
                                       SourceLoc loc) {
  std::string folder = ".";
  const size_t kSlash = name.rfind('/');
  if (kSlash == 0) {
    folder = "/";
  } else if (kSlash != std::string::npos) {
    folder = name.substr(0, kSlash);
  }
  if (ctx.Vcd().files.folder_is_writable(folder)) return;
  ctx.GetDiag().Error(loc, "$dumpports cannot write dump file at path: " + name,
                      Subclause("21.7.3.1"));
}

std::string FlattenHierPath(const Expr* arg) {
  std::vector<std::string_view> parts;
  while (arg->kind == ExprKind::kMemberAccess) {
    parts.push_back(arg->rhs->text);
    arg = arg->lhs;
  }
  parts.push_back(arg->text);
  std::string path;
  for (auto it = parts.rbegin(); it != parts.rend(); ++it) {
    if (!path.empty()) path.push_back('.');
    path.append(*it);
  }
  return path;
}

namespace {

constexpr size_t kNoFilename = std::numeric_limits<size_t>::max();

struct VcdCall {
  const Expr* expr;
  SimContext& ctx;
  Arena& arena;
};

struct VcdTask {
  std::string_view name;
  void (*run)(const VcdCall& call);
  size_t filename_at;
};

std::string DumpScopePath(const Expr* arg, const VcdCall& call) {
  const bool kMember = arg->kind == ExprKind::kMemberAccess;
  if (!kMember && arg->kind != ExprKind::kSelect) return std::string(arg->text);
  std::string holder = DumpScopePath(kMember ? arg->lhs : arg->base, call);
  if (call.ctx.FindVariable(holder) != nullptr) return holder;
  if (kMember) return holder + "." + std::string(arg->rhs->text);
  const auto kIndex = static_cast<int32_t>(
      EvalExpr(arg->index, call.ctx, call.arena).ToUint64());
  return holder + "[" + std::to_string(kIndex) + "]";
}

void RunDumpfile(const VcdCall& call) {
  const std::vector<Expr*>& args = call.expr->args;
  VcdDumpState& dumps = call.ctx.Vcd();
  if (args.empty()) {
    dumps.SetDumpFileLiteral({});
    dumps.SetDumpFileName("dump.vcd");
  } else {
    dumps.SetDumpFileLiteral(VpiExprDecompile(args[0]));
    dumps.SetDumpFileName(EvalStringArg(args[0], call.ctx, call.arena));
  }
  call.ctx.OpenVcdDumpFromTask(VcdFileType::kFourState);
}

void RunDumpvars(const VcdCall& call) {
  const std::vector<Expr*>& args = call.expr->args;
  VcdWriter* vcd = call.ctx.OpenVcdDumpFromTask(VcdFileType::kFourState);
  const uint64_t kNow = call.ctx.CurrentTime().ticks;
  if (!call.ctx.Vcd().RegisterDumpvarsTime(kNow)) {
    call.ctx.GetDiag().Error(
        call.expr->range.start,
        "all $dumpvars tasks must execute at the same simulation time",
        Subclause("21.7.1.2"));
    return;
  }
  if (vcd == nullptr) return;
  if (args.size() < 2) {
    vcd->DumpAllValues(kNow);
    return;
  }
  std::vector<std::string> paths;
  paths.reserve(args.size() - 1);
  for (size_t i = 1; i < args.size(); ++i)
    paths.push_back(DumpScopePath(args[i], call));
  const std::vector<std::string_view> kScopes(paths.begin(), paths.end());
  const uint64_t kLevel = EvalExpr(args[0], call.ctx, call.arena).ToUint64();
  vcd->DumpScopeSelectedValues(kScopes, kLevel, kNow);
}

void RunDumplimit(const VcdCall& call) {
  VcdDump& dump = call.ctx.Vcd().four_state;
  dump.size_limit =
      EvalExpr(call.expr->args[0], call.ctx, call.arena).ToUint64();
  if (dump.writer != nullptr) dump.writer->SetSizeLimit(dump.size_limit);
}

std::string_view WhatNamesNoModule(const Expr& entry, const std::string& path,
                                   SimContext& ctx) {
  switch (entry.kind) {
    case ExprKind::kStringLiteral:
      return "a string literal";
    case ExprKind::kIdentifier:
    case ExprKind::kMemberAccess:
    case ExprKind::kSelect:
      return ctx.FindVariable(path) != nullptr ? "a variable" : "";
    default:
      return "an expression";
  }
}

bool LastArgumentIsAFilename(const VcdCall& call) {
  const std::vector<Expr*>& args = call.expr->args;
  if (args.empty() || args.back() == nullptr) return false;
  const Expr& last = *args.back();
  return !WhatNamesNoModule(last, DumpScopePath(&last, call), call.ctx).empty();
}

std::string FaultOfDumpportsScope(const Expr& entry, const std::string& scope,
                                  const std::vector<std::string>& scopes,
                                  SimContext& ctx) {
  const std::string_view kNamed = WhatNamesNoModule(entry, scope, ctx);
  if (!kNamed.empty()) {
    return "$dumpports scope_list entry must be a module, not " +
           std::string(kNamed);
  }
  if (std::ranges::contains(scopes, scope))
    return "$dumpports scope_list entries must be unique";
  if (!ctx.Vcd().RegisterDumpportsScope(scope))
    return "$dumpports scope already named by an earlier call";
  return {};
}

std::vector<std::string> CollectDumpportsScopes(const VcdCall& call,
                                                size_t scope_end) {
  std::vector<std::string> scopes;
  for (size_t i = 0; i < scope_end; ++i) {
    const Expr* entry = call.expr->args[i];
    if (entry == nullptr) continue;
    std::string scope = DumpScopePath(entry, call);
    std::string fault = FaultOfDumpportsScope(*entry, scope, scopes, call.ctx);
    if (fault.empty()) {
      scopes.push_back(std::move(scope));
    } else {
      call.ctx.GetDiag().Error(entry->range.start, std::move(fault),
                               Subclause("21.7.3.1"));
    }
  }
  return scopes;
}

void RunDumpports(const VcdCall& call) {
  const std::vector<Expr*>& args = call.expr->args;
  const SourceLoc kAt = call.expr->range.start;
  const uint64_t kNow = call.ctx.CurrentTime().ticks;
  VcdDumpState& dumps = call.ctx.Vcd();
  if (!dumps.RegisterDumpportsTime(kNow)) {
    call.ctx.GetDiag().Error(
        kAt, "all $dumpports tasks must execute at the same simulation time",
        Subclause("21.7.3.1"));
    return;
  }
  dumps.AddDumpportsCommand(VpiExprDecompile(call.expr));
  const bool kNamesAFile = LastArgumentIsAFilename(call);
  dumps.SetDumpportsFileName(
      kNamesAFile ? EvalStringArg(args.back(), call.ctx, call.arena)
                  : "dumpports.vcd");
  const std::string& file = dumps.GetDumpportsFileName();
  CheckDumpportsFileWritable(file, call.ctx, kAt);
  if (kNamesAFile && !dumps.RegisterDumpportsFile(file)) {
    call.ctx.GetDiag().Error(
        kAt, "$dumpports may not name the same output file more than once",
        Subclause("21.7.3.1"));
  }
  VcdWriter* vcd = call.ctx.OpenVcdDumpFromTask(VcdFileType::kExtended);
  if (vcd == nullptr) return;
  const size_t kScopeEnd = args.size() - (kNamesAFile ? 1 : 0);
  vcd->SchedulePortDumpStart(CollectDumpportsScopes(call, kScopeEnd), kNow);
}

void RunDumpportslimit(const VcdCall& call) {
  const std::vector<Expr*>& args = call.expr->args;
  if (args.empty() || args[0] == nullptr) {
    call.ctx.GetDiag().Error(call.expr->range.start,
                             "$dumpportslimit requires a filesize argument",
                             Subclause("21.7.3.4"));
    return;
  }
  const uint64_t kLimit = EvalExpr(args[0], call.ctx, call.arena).ToUint64();
  VcdWriter* vcd = call.ctx.Vcd().GetDumpportsWriter();
  if (vcd != nullptr) vcd->SetSizeLimit(kLimit);
}

using VcdAction = void (*)(VcdWriter& vcd, uint64_t now);

void ActOnOpenDump(VcdWriter* vcd, const SimContext& ctx, VcdAction act) {
  if (vcd != nullptr) act(*vcd, ctx.CurrentTime().ticks);
}

void Checkpoint(VcdWriter& vcd, uint64_t now) { vcd.DumpAll(now); }

void Suspend(VcdWriter& vcd, uint64_t now) { vcd.DumpOff(now); }

void Resume(VcdWriter& vcd, uint64_t now) { vcd.DumpOn(now); }

void Flush(VcdWriter& vcd, uint64_t) { vcd.Flush(); }

void SuspendWhenDumping(VcdWriter& vcd, uint64_t now) {
  if (vcd.IsEnabled()) vcd.DumpOff(now);
}

void ResumeWhenSuspended(VcdWriter& vcd, uint64_t now) {
  if (!vcd.IsEnabled()) vcd.DumpOn(now);
}

template <VcdAction Act>
void RunOnVariables(const VcdCall& call) {
  ActOnOpenDump(call.ctx.Vcd().GetVcdWriter(), call.ctx, Act);
}

template <VcdAction Act>
void RunOnPorts(const VcdCall& call) {
  ActOnOpenDump(call.ctx.Vcd().GetDumpportsWriter(), call.ctx, Act);
}

void RunVcdclose(const VcdCall& call) { call.ctx.CloseDumpportsDump(); }

constexpr VcdTask kVcdTasks[] = {
    {"$dumpfile", RunDumpfile, kNoFilename},
    {"$dumpvars", RunDumpvars, kNoFilename},
    {"$dumplimit", RunDumplimit, kNoFilename},
    {"$dumpall", RunOnVariables<Checkpoint>, kNoFilename},
    {"$dumpoff", RunOnVariables<Suspend>, kNoFilename},
    {"$dumpon", RunOnVariables<Resume>, kNoFilename},
    {"$dumpflush", RunOnVariables<Flush>, kNoFilename},
    {"$dumpports", RunDumpports, kNoFilename},
    {"$dumpportslimit", RunDumpportslimit, 1},
    {"$dumpportsall", RunOnPorts<Checkpoint>, 0},
    {"$dumpportsoff", RunOnPorts<SuspendWhenDumping>, 0},
    {"$dumpportson", RunOnPorts<ResumeWhenSuspended>, 0},
    {"$dumpportsflush", RunOnPorts<Flush>, 0},
    {"$vcdclose", RunVcdclose, 0},
};

bool NamesAFileNoDumpportsNamed(const VcdTask& task, const VcdCall& call) {
  const std::vector<Expr*>& args = call.expr->args;
  if (args.size() <= task.filename_at || args[task.filename_at] == nullptr)
    return false;
  return !call.ctx.Vcd().IsDumpportsFile(
      EvalStringArg(args[task.filename_at], call.ctx, call.arena));
}

}  // namespace

bool IsVcdSysCall(std::string_view name) {
  return std::ranges::contains(kVcdTasks, name, &VcdTask::name);
}

Logic4Vec EvalVcdSysCall(const Expr* expr, SimContext& ctx, Arena& arena,
                         std::string_view name) {
  const VcdCall kCall{.expr = expr, .ctx = ctx, .arena = arena};
  const VcdTask& task = *std::ranges::find(kVcdTasks, name, &VcdTask::name);
  if (!NamesAFileNoDumpportsNamed(task, kCall)) task.run(kCall);
  return MakeLogic4VecVal(arena, 1, 0);
}

}  // namespace delta
