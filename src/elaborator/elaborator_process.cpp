#include <algorithm>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
#include <ranges>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/class_property_driver_names.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_process_validate.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/global_clock_assertion_event.h"
#include "elaborator/part_reads.h"
#include "elaborator/procedure_targets.h"
#include "elaborator/rtlir.h"
#include "elaborator/sensitivity.h"
#include "elaborator/variable_writers.h"
#include "elaborator/writer_conflicts.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

RtlirNet MakeImplicitPortNet(std::string_view name, uint32_t port_width,
                             bool port_is_signed, NetType default_nettype) {
  RtlirNet net;
  net.name = name;
  net.net_type = default_nettype;
  net.width = port_width == 0 ? 1 : port_width;
  net.is_signed = port_is_signed;
  return net;
}

uint32_t LookupLhsWidth(const Expr* lhs, const RtlirModule* mod) {
  std::string_view name = LhsSignalName(lhs);
  if (name.empty()) return 0;
  return LookupNameWidth(name, mod);
}

uint32_t LookupNameWidth(std::string_view name, const RtlirModule* mod) {
  for (const auto& v : mod->variables) {
    if (v.name == name) return v.width;
  }
  for (const auto& n : mod->nets) {
    if (n.name == name) return n.width;
  }
  for (const auto& p : mod->ports) {
    if (p.Declares(name)) return p.width;
  }
  return 0;
}

RtlirProcessKind MapAlwaysKind(AlwaysKind ak) {
  switch (ak) {
    case AlwaysKind::kAlways:
      return RtlirProcessKind::kAlways;
    case AlwaysKind::kAlwaysComb:
      return RtlirProcessKind::kAlwaysComb;
    case AlwaysKind::kAlwaysFF:
      return RtlirProcessKind::kAlwaysFF;
    default:
      return RtlirProcessKind::kAlwaysLatch;
  }
}

static Stmt* BuildProcessBody(const ModuleItem* item,
                              const ProcessBuildEnv& env) {
  if (env.global_clocking_event == nullptr) return item->body;
  return SubstituteGlobalClockEventControls(
      item->body, *env.global_clocking_event, env.arena);
}

static RtlirProcess BuildProcessWithSensitivity(RtlirProcessKind kind,
                                                ModuleItem* item,
                                                const ProcessBuildEnv& env) {
  RtlirProcess proc;
  proc.kind = kind;
  proc.loc = item->loc;
  proc.body = BuildProcessBody(item, env);
  proc.sensitivity = item->sensitivity;
  if (env.global_clocking_event != nullptr) {
    SubstituteGlobalClockLeadingEvent(proc.sensitivity,
                                      *env.global_clocking_event);
  }
  proc.is_star_sensitivity = item->is_star_sensitivity;
  bool needs_infer = (kind == RtlirProcessKind::kAlwaysComb ||
                      kind == RtlirProcessKind::kAlwaysLatch);
  if (needs_infer && proc.sensitivity.empty()) {
    proc.sensitivity = InferSensitivity(proc.body, env.arena, env.func_map,
                                        true, env.const_names);
  }
  if (kind == RtlirProcessKind::kAlways && item->is_star_sensitivity) {
    proc.sensitivity =
        InferSensitivity(proc.body, env.arena, nullptr, false, env.const_names);
  }
  return proc;
}

void AddProcess(RtlirProcessKind kind, ModuleItem* item, RtlirModule* mod,
                const ProcessBuildEnv& env, const ScopeMap& params) {
  RtlirProcess proc = BuildProcessWithSensitivity(kind, item, env);
  static const std::unordered_set<std::string> kNoTasks;
  ValidateProcess(kind, item, proc, env.diag,
                  env.task_names != nullptr ? *env.task_names : kNoTasks);
  proc.attrs = ResolveAttributes(item->attrs, env.diag, params);
  if (kind == RtlirProcessKind::kAlwaysComb ||
      kind == RtlirProcessKind::kAlwaysLatch) {
    proc.part_reads =
        InferPartReads(proc.body, *env.func_map, params, env.arena);
  }
  mod->processes.push_back(proc);
}

void AddStaticAssertionProcess(RtlirProcessKind kind, ModuleItem* item,
                               RtlirModule* mod, const ProcessBuildEnv& env) {
  RtlirProcess proc = BuildProcessWithSensitivity(kind, item, env);
  ValidateProcess(kind, item, proc, env.diag, {});
  proc.is_static_assertion = true;
  mod->processes.push_back(proc);
}

using PrefixSet = std::unordered_set<std::string>;

static void CollectStmtLhsPrefixes(const Stmt* stmt, PrefixSet& out,
                                   const DriverPrefixer& prefix_of) {
  const TargetSink kTake = [&out](const std::string& prefix, const Expr*) {
    out.insert(prefix);
  };
  ForEachTargetIn(stmt, {prefix_of, kTake});
}

static void CollectProcedureLhsPrefixes(const Stmt* body,
                                        const FuncMap* func_map, PrefixSet& out,
                                        const DriverPrefixer& prefix_of) {
  CollectStmtLhsPrefixes(body, out, prefix_of);
  const TargetSink kTake = [&out](const std::string& prefix, const Expr*) {
    out.insert(prefix);
  };
  ForEachTargetOfCalls(body, *func_map, {prefix_of, kTake});
}

struct TrailingSelect {
  std::string_view base;
  int64_t low;
  int64_t high;
};

static std::optional<TrailingSelect> SplitTrailingSelect(std::string_view p) {
  const size_t kOpen = p.rfind('[');
  if (kOpen == std::string_view::npos || p.back() != ']') return std::nullopt;
  const char* begin = p.data() + kOpen + 1;
  const char* end = p.data() + p.size() - 1;
  TrailingSelect sel{p.substr(0, kOpen), 0, 0};
  const std::from_chars_result kLow = std::from_chars(begin, end, sel.low);
  sel.high = sel.low;
  if (kLow.ptr != end) {
    const std::from_chars_result kHigh =
        std::from_chars(kLow.ptr + 1, end, sel.high);
    static_cast<void>(kHigh);
  }
  return sel;
}

bool PrefixesOverlap(const std::string& a, const std::string& b) {
  if (a == b) return true;
  auto sa = SplitTrailingSelect(a);
  auto sb = SplitTrailingSelect(b);
  if (sa && sb && sa->base == sb->base)
    return sa->low <= sb->high && sb->low <= sa->high;
  if (a.size() < b.size())
    return b.compare(0, a.size(), a) == 0 &&
           (b[a.size()] == '.' || b[a.size()] == '[');
  if (b.size() < a.size())
    return a.compare(0, b.size(), b) == 0 &&
           (a[b.size()] == '.' || a[b.size()] == '[');
  return false;
}

struct ProcInfo {
  SourceLoc loc;
  std::unordered_set<std::string> lhs;
  ModuleItemKind kind;
};

struct ProcessDriverSets {
  std::vector<ProcInfo>& procs;
  std::unordered_set<std::string>& cont_assign_lhs;
  std::unordered_set<std::string>& general_proc_lhs;
};

static const char* ProcessKindLabel(ModuleItemKind k) {
  switch (k) {
    case ModuleItemKind::kAlwaysFFBlock:
      return "always_ff";
    case ModuleItemKind::kAlwaysLatchBlock:
      return "always_latch";
    default:
      return "always_comb";
  }
}

static ProcInfo MakeProcInfo(const ModuleItem* item, const FuncMap* func_map,
                             const DriverPrefixer& prefix_of) {
  ProcInfo info;
  info.loc = item->loc;
  info.kind = item->kind;
  CollectProcedureLhsPrefixes(item->body, func_map, info.lhs, prefix_of);
  return info;
}

static std::vector<const Expr*> ContinuousTargets(const ModuleItem* item) {
  if (item->kind == ModuleItemKind::kContAssign) return {item->assign_lhs};
  if (item->kind != ModuleItemKind::kGateInst &&
      item->kind != ModuleItemKind::kUdpInst)
    return {};
  std::span<Expr* const> outputs = PrimitiveOutputTerminals(item);
  return {outputs.begin(), outputs.end()};
}

namespace {

struct DriverTarget {
  const Expr* expr = nullptr;
  const RtlirModuleInst* inst = nullptr;
  const RtlirPortBinding* binding = nullptr;
};

bool AssignsVariables(const DriverTarget& target) {
  return target.inst == nullptr ||
         target.binding->direction == Direction::kOutput;
}

class ContinuousDrivers {
 public:
  explicit ContinuousDrivers(const RtlirModule& mod) {
    for (const RtlirModuleInst& child : mod.children) {
      if (child.gen_block_path.empty() && child.resolved != nullptr &&
          !child.resolved->is_checker)
        children_[child.item].push_back(&child);
    }
  }

  std::vector<DriverTarget> Of(const ModuleItem* item) const {
    std::vector<DriverTarget> targets;
    for (const Expr* target : ContinuousTargets(item))
      targets.push_back({target});
    const auto kInstances = children_.find(item);
    if (kInstances == children_.end()) return targets;
    for (const RtlirModuleInst* inst : kInstances->second) {
      for (const RtlirPortBinding& binding : inst->port_bindings) {
        if ((binding.direction == Direction::kOutput ||
             binding.direction == Direction::kInout) &&
            binding.connection != nullptr)
          AddParts({binding.connection, inst, &binding}, targets);
      }
    }
    return targets;
  }

 private:
  static void AddParts(const DriverTarget& connected,
                       std::vector<DriverTarget>& targets) {
    const ExprKind kKind = connected.expr->kind;
    if (kKind != ExprKind::kConcatenation &&
        kKind != ExprKind::kAssignmentPattern) {
      targets.push_back(connected);
      return;
    }
    for (const Expr* part : connected.expr->elements)
      AddParts({part, connected.inst, connected.binding}, targets);
  }

  std::unordered_map<const ModuleItem*, std::vector<const RtlirModuleInst*>>
      children_;
};

}  // namespace

static void CollectContinuousPrefixes(
    const std::vector<DriverTarget>& targets, const DriverPrefixer& prefix_of,
    std::unordered_set<std::string>& prefixes) {
  for (const DriverTarget& target : targets) {
    if (!AssignsVariables(target) ||
        (target.inst != nullptr &&
         target.expr->kind == ExprKind::kIdentifier)) {
      continue;
    }
    std::string prefix = prefix_of(target.expr);
    if (!prefix.empty()) prefixes.insert(std::move(prefix));
  }
}

static void CollectProcessLhsInfo(const ModuleDecl* decl,
                                  const ContinuousDrivers& continuous,
                                  const ProcessDriverSets& drivers,
                                  const FuncMap* func_map,
                                  const DriverPrefixer& prefix_of) {
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kAlwaysCombBlock ||
        item->kind == ModuleItemKind::kAlwaysLatchBlock ||
        item->kind == ModuleItemKind::kAlwaysFFBlock) {
      drivers.procs.push_back(MakeProcInfo(item, func_map, prefix_of));
    }
    CollectContinuousPrefixes(continuous.Of(item), prefix_of,
                              drivers.cont_assign_lhs);
    if (item->kind == ModuleItemKind::kAlwaysBlock ||
        item->kind == ModuleItemKind::kInitialBlock ||
        item->kind == ModuleItemKind::kFinalBlock) {
      CollectProcedureLhsPrefixes(item->body, func_map,
                                  drivers.general_proc_lhs, prefix_of);
    }
  }
}

static void CheckMultiProcDriver(const std::string& prefix, size_t i,
                                 const std::vector<ProcInfo>& procs,
                                 DiagEngine& diag) {
  for (size_t j = i + 1; j < procs.size(); ++j) {
    for (const auto& other : procs[j].lhs) {
      if (PrefixesOverlap(prefix, other)) {
        diag.Error(procs[j].loc,
                   std::format("variable '{}' driven by multiple "
                               "always_comb/always_latch/always_ff "
                               "processes",
                               prefix),
                   Subclause("9.2.2.2"));
        break;
      }
    }
  }
}

static void CheckContAssignConflict(
    const std::string& var, const ProcInfo& proc,
    const std::unordered_set<std::string>& cont_assign_lhs, DiagEngine& diag) {
  for (const auto& ca : cont_assign_lhs) {
    if (PrefixesOverlap(var, ca)) {
      diag.Error(proc.loc,
                 std::format("variable '{}' driven by {} and "
                             "continuous assignment",
                             var, ProcessKindLabel(proc.kind)),
                 Subclause("10.3.2"));
      break;
    }
  }
}

static void CheckGeneralProcOverlap(
    const std::string& var, const ProcInfo& proc,
    const std::unordered_set<std::string>& general_proc_lhs, DiagEngine& diag) {
  for (const auto& other : general_proc_lhs) {
    if (PrefixesOverlap(var, other)) {
      diag.Error(
          proc.loc,
          std::format("variable '{}' driven by {} and "
                      "another process",
                      var, ProcessKindLabel(proc.kind)),
          Subclause(proc.kind == ModuleItemKind::kAlwaysFFBlock ? "9.2.2.4"
                                                                : "9.2.2.2"));
      return;
    }
  }
}

static void CheckGeneralProcConflict(
    const std::vector<ProcInfo>& procs,
    const std::unordered_set<std::string>& general_proc_lhs, DiagEngine& diag) {
  for (const auto& proc : procs) {
    for (const auto& var : proc.lhs)
      CheckGeneralProcOverlap(var, proc, general_proc_lhs, diag);
  }
}

static void CheckDriverConflicts(
    const std::vector<ProcInfo>& procs,
    const std::unordered_set<std::string>& cont_assign_lhs,
    const std::unordered_set<std::string>& general_proc_lhs, DiagEngine& diag) {
  for (size_t i = 0; i < procs.size(); ++i) {
    for (const auto& var : procs[i].lhs) {
      CheckContAssignConflict(var, procs[i], cont_assign_lhs, diag);
      CheckMultiProcDriver(var, i, procs, diag);
    }
  }
  CheckGeneralProcConflict(procs, general_proc_lhs, diag);
}

void Elaborator::CheckAlwaysCombMultiDriver(const ModuleDecl* decl,
                                            RtlirModule* mod) {
  std::vector<ProcInfo> procs;
  std::unordered_set<std::string> cont_assign_lhs;
  std::unordered_set<std::string> general_proc_lhs;
  ScopeMap scope = BuildConstantScope(mod);
  CollectProcessLhsInfo(
      decl, ContinuousDrivers(*mod), {procs, cont_assign_lhs, general_proc_lhs},
      &func_decls_,
      [&](const Expr* target) { return LongestStaticPrefix(target, scope); });
  CheckDriverConflicts(procs, cont_assign_lhs, general_proc_lhs, diag_);
}

struct InputTarget {
  std::string prefix;
  bool whole;
};

static void AddPartsBehind(const Expr* expr, ClassPropertyDriverNames& names,
                           std::vector<InputTarget>& inputs) {
  for (const Expr* part : expr->elements) AddPartsBehind(part, names, inputs);
  std::string prefix = names.DriverPrefix(expr);
  const bool kWhole = expr->kind == ExprKind::kIdentifier;
  if (!prefix.empty()) inputs.push_back({std::move(prefix), kWhole});
}

static std::vector<InputTarget> InputTargets(
    const ModuleDecl* decl, const RtlirModule& mod,
    const std::unordered_set<std::string>& nets,
    ClassPropertyDriverNames& names) {
  std::vector<InputTarget> inputs;
  for (const RtlirPort& port : mod.ports) {
    if (port.direction != Direction::kInput) continue;
    if (!port.is_explicit_named) {
      inputs.push_back({std::string(port.name), true});
    } else if (!decl->is_non_ansi_ports && port.port_expr != nullptr) {
      AddPartsBehind(port.port_expr, names, inputs);
    }
  }
  for (const PortDecl& port : decl->port_expr_objects) {
    if (port.direction == Direction::kInput)
      inputs.push_back({std::string(port.name), true});
  }
  std::erase_if(inputs, [&](const InputTarget& input) {
    return nets.contains(
        input.prefix.substr(0, input.prefix.find_first_of(".[")));
  });
  return inputs;
}

static void ReportAssignedInput(SourceLoc loc, std::string_view written,
                                DiagEngine& diag) {
  diag.Error(loc,
             std::format("'{}' is assigned by an input port and cannot be the "
                         "target of an assignment",
                         written),
             Subclause("6.5"));
}

static void CheckPartsOfInputs(const ModuleDecl* decl,
                               const std::vector<InputTarget>& inputs,
                               const std::vector<Writer>& writers,
                               ClassPropertyDriverNames& names,
                               DiagEngine& diag) {
  for (const Writer& writer : writers) {
    if (writer.kind == WriterKind::kContinuous && writer.writes_variables &&
        std::ranges::any_of(inputs, [&](const InputTarget& input) {
          return (WritesAPart(writer) || !input.whole) &&
                 PrefixesOverlap(input.prefix, writer.driver);
        }))
      ReportAssignedInput(writer.loc, writer.written, diag);
  }
  const DriverPrefixer kJudged = [&](const Expr* target) {
    std::string prefix = names.DriverPrefix(target);
    if (std::ranges::any_of(inputs, [&](const InputTarget& input) {
          return !input.whole && PrefixesOverlap(input.prefix, prefix);
        }))
      ReportAssignedInput(target->range.start, prefix, diag);
    return prefix;
  };
  std::unordered_set<std::string> judged;
  for (const ModuleItem* item : decl->items) {
    if (IsProceduralItemKind(item->kind))
      CollectStmtLhsPrefixes(item->body, judged, kJudged);
  }
}

static std::unordered_set<std::string> NetsDeclaredIn(const RtlirModule& mod) {
  std::unordered_set<std::string> nets;
  for (const auto& net : mod.nets) nets.emplace(net.name);
  for (const auto& port : mod.ports) {
    if (port.net_type != NetType::kNone && !port.is_explicit_named)
      nets.emplace(port.name);
  }
  return nets;
}

void Elaborator::RecordWriters(const ModuleDecl* decl, RtlirModule* mod) {
  const ScopeMap kScope = BuildConstantScope(mod);
  const std::unordered_set<std::string> kNets = NetsDeclaredIn(*mod);
  ClassPropertyDriverNames names(
      [this](const DataType& type) { return ClassTypeOf(type); },
      {unit_, kScope, typedefs_, arena_});
  std::vector<Writer> writers = WritersAmong(
      decl->items, {.mod = *mod,
                    .constants = kScope,
                    .names = names,
                    .names_net =
                        [&](std::string_view root, SourceLoc loc) {
                          return kNets.contains(std::string(root)) ||
                                 RootNamesNet(root, loc);
                        },
                    .drives_outward =
                        [this](const RtlirModuleInst& inst,
                               const RtlirPortBinding& binding) {
                          return DrivesOutward(inst, binding);
                        }});
  CheckPartsOfInputs(decl, InputTargets(decl, *mod, kNets, names), writers,
                     names, diag_);
  writers_[mod].push_back({.writers = std::move(writers)});
}

void Elaborator::JudgeWritersOf(const RtlirDesign& design) {
  JudgeWriters(
      design, writers_,
      [this](const RtlirModule& holder, const std::string& path) {
        return module_scope_names_[&holder].uwire_drivers.DrivesPath(path);
      },
      diag_);
}

}  // namespace delta
