#include <algorithm>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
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
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_process_validate.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/global_clock_assertion_event.h"
#include "elaborator/handle_paths.h"
#include "elaborator/part_reads.h"
#include "elaborator/procedure_targets.h"
#include "elaborator/rtlir.h"
#include "elaborator/sensitivity.h"
#include "elaborator/storage_shape.h"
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

TrailingSelect SelectEnding(std::string_view p) {
  const size_t kOpen = p.rfind('[');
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

static std::optional<TrailingSelect> SplitTrailingSelect(std::string_view p) {
  if (!p.ends_with(']')) return std::nullopt;
  return SelectEnding(p);
}

static bool Holds(std::string_view holder, std::string_view part) {
  if (!part.starts_with(holder)) return false;
  return part.size() == holder.size() || part[holder.size()] == '.' ||
         part[holder.size()] == '[';
}

static bool LastSelectReaches(std::string_view a, std::string_view b) {
  const std::optional<TrailingSelect> kLast = SplitTrailingSelect(a);
  if (!kLast || !Holds(kLast->base, b)) return false;
  const std::size_t kClose = b.find(']', kLast->base.size());
  const std::optional<TrailingSelect> kOther =
      SplitTrailingSelect(b.substr(0, kClose + 1));
  return kOther && kOther->base == kLast->base && kLast->low <= kOther->high &&
         kOther->low <= kLast->high;
}

bool PrefixesOverlap(const std::string& a, const std::string& b) {
  return Holds(a, b) || Holds(b, a) || LastSelectReaches(a, b) ||
         LastSelectReaches(b, a);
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

struct InputRules {
  const std::vector<InputTarget>& inputs;
  const TargetTest& is_behind_handle;
  ClassPropertyDriverNames& names;
  DiagEngine& diag;
};

static void CheckPartsOfInputs(const ModuleDecl* decl,
                               const std::vector<Writer>& writers,
                               const InputRules& rules) {
  for (const Writer& writer : writers) {
    if (writer.kind == WriterKind::kContinuous && writer.writes_variables &&
        std::ranges::any_of(rules.inputs,
                            [&](const InputTarget& input) {
                              return (WritesAPart(writer) || !input.whole) &&
                                     PrefixesOverlap(input.prefix,
                                                     writer.driver);
                            }) &&
        !rules.is_behind_handle(*writer.target))
      ReportAssignedInput(writer.loc, writer.written, rules.diag);
  }
  const DriverPrefixer kJudged = [&](const Expr* target) {
    std::string prefix = rules.names.DriverPrefix(target);
    if (std::ranges::any_of(rules.inputs,
                            [&](const InputTarget& input) {
                              return !input.whole &&
                                     PrefixesOverlap(input.prefix, prefix);
                            }) &&
        !rules.is_behind_handle(*target))
      ReportAssignedInput(target->range.start,
                          rules.names.WrittenPrefix(target), rules.diag);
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
    if (port.net_type != NetType::kNone) nets.emplace(port.name);
  }
  return nets;
}

void Elaborator::WithNamesOfWritten(
    const RtlirModule& mod, const ScopeMap& scope,
    const std::function<void(ClassPropertyDriverNames&)>& use) {
  InExprTypeScope(mod, [&](const ExprTypeScope& types) {
    ClassPropertyDriverNames names(
        [this](const DataType& type) { return ClassTypeOf(type); },
        [&](const ClassSpecialization& handle, std::string_view property) {
          return MemberTypeOf(handle, property, scope);
        },
        {unit_, scope, typedefs_, arena_, specialization_names_, types});
    use(names);
  });
}

TargetTest Elaborator::BehindHandleIn(const RtlirModule& mod) const {
  return [this, &mod](const Expr& target) {
    return ReachesBehindHandle(*unit_, mod, gen_prefix_scopes_, target);
  };
}

const std::vector<Writer>& Elaborator::RecordWriters(
    const std::vector<const ModuleItem*>& items, const RtlirModule& mod,
    const ScopeMap& scope, ClassPropertyDriverNames& names) {
  std::vector<ScopeWriters>& recorded = writers_[&mod];
  recorded.push_back(
      {.block = gen_block_path_,
       .writers = WritersAmong(
           items, {.mod = mod,
                   .block = gen_block_path_,
                   .constants = scope,
                   .names = names,
                   .names_net =
                       [this](std::string_view root, SourceLoc loc) {
                         return RootNamesNet(root, loc);
                       },
                   .drives_outward =
                       [this](const RtlirModuleInst& inst,
                              const RtlirPortBinding& binding) {
                         return DrivesOutward(inst, binding);
                       }})});
  return recorded.back().writers;
}

void Elaborator::RecordWritersAmong(const std::vector<const ModuleItem*>& items,
                                    RtlirModule* mod) {
  const ScopeMap kScope = BuildConstantScope(mod);
  WithNamesOfWritten(*mod, kScope, [&](ClassPropertyDriverNames& names) {
    RecordWriters(items, *mod, kScope, names);
  });
}

void Elaborator::RecordWritersOfModule(const ModuleDecl* decl,
                                       RtlirModule* mod) {
  const ScopeMap kScope = BuildConstantScope(mod);
  WithNamesOfWritten(*mod, kScope, [&](ClassPropertyDriverNames& names) {
    const std::vector<Writer>& writers = RecordWriters(
        {decl->items.begin(), decl->items.end()}, *mod, kScope, names);
    CheckPartsOfInputs(
        decl, writers,
        {.inputs = InputTargets(decl, *mod, NetsDeclaredIn(*mod), names),
         .is_behind_handle = BehindHandleIn(*mod),
         .names = names,
         .diag = diag_});
  });
}

void Elaborator::JudgeWritersOf(const RtlirDesign& design) {
  JudgeWriters(
      design, writers_,
      {.unit = *unit_,
       .specializations = specialization_names_,
       .static_part =
           [this](const RtlirModule& holder, const ClassSpecialization& handle,
                  std::string_view element) {
             std::optional<std::string> part;
             WithNamesOfWritten(holder, BuildParamScope(&holder, {}),
                                [&](ClassPropertyDriverNames& names) {
                                  part = names.StaticPart(handle, element);
                                });
             return part;
           },
       .drives_uwire =
           [this](const RtlirModule& holder, std::string_view net,
                  const OperandBits& bits) {
             return module_scope_names_[&holder]
                 .uwire_drivers.EveryNet()
                 .Drives(net, bits);
           },
       .is_initialized =
           [this](const RtlirModule& holder, const std::string& name) {
             return module_scope_names_[&holder].initialized.contains(name);
           }},
      diag_);
}

}  // namespace delta
