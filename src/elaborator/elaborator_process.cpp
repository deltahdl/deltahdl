#include <charconv>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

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
#include "elaborator/input_ports.h"
#include "elaborator/outer_subroutines.h"
#include "elaborator/part_reads.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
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

ClassPropertyDriverNames Elaborator::NamesWith(const ScopeMap& scope,
                                               const ExprTypeScope& types) {
  return {[this](const DataType& type) { return ClassTypeOf(type); },
          [this, &scope](const ClassSpecialization& handle,
                         std::string_view property) {
            return MemberTypeOf(handle, property, scope);
          },
          {unit_, scope, typedefs_, arena_, specialization_names_, types}};
}

void Elaborator::WithNamesOfWritten(
    const RtlirModule& mod, const ScopeMap& scope,
    const std::function<void(ClassPropertyDriverNames&)>& use) {
  InExprTypeScope(mod, [&](const ExprTypeScope& types) {
    ClassPropertyDriverNames names = NamesWith(scope, types);
    use(names);
  });
}

TargetTest Elaborator::BehindHandleIn(const RtlirModule& mod) const {
  return [this, &mod](const Expr& target) {
    return ReachesBehindHandle(*unit_, mod, gen_prefix_scopes_, target);
  };
}

const std::vector<Writer>& Elaborator::WritersOfOuter(
    const ModuleItem& subroutine) {
  const auto [kAt, kFresh] = outer_writers_.try_emplace(&subroutine);
  if (!kFresh) return kAt->second;
  static const RtlirModule kNoModule{};
  static const HierPath kNoBlock{};
  const PackageDecl* const kAround =
      std::exchange(type_ref_package_, PackageHolding(*unit_, subroutine));
  const ScopeMap kScope = UnitProcedureConstants();
  InUnitExprTypeScope([&](const ExprTypeScope& types) {
    ClassPropertyDriverNames names = NamesWith(kScope, types);
    kAt->second = WritersInOuter(
        subroutine,
        {.mod = kNoModule,
         .block = kNoBlock,
         .constants = kScope,
         .names = names,
         .names_net = [](std::string_view, SourceLoc) { return false; },
         .drives_outward = [](const RtlirModuleInst&,
                              const RtlirPortBinding&) { return false; }});
  });
  type_ref_package_ = kAround;
  return kAt->second;
}

std::vector<Writer> Elaborator::WritersOfOuterSubroutines() {
  std::vector<Writer> writers;
  const auto kAdd = [&](const std::vector<ModuleItem*>& items) {
    for (const ModuleItem* item : items) {
      if (!IsSubroutine(*item)) continue;
      const std::vector<Writer>& own = WritersOfOuter(*item);
      writers.insert(writers.end(), own.begin(), own.end());
    }
  };
  for (const PackageDecl* package : unit_->packages) kAdd(package->items);
  kAdd(unit_->cu_items);
  return writers;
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
                   .bodies = GenerateBodies(),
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
                       },
                   .called_outside =
                       [&](const Expr& call, const ModuleItem* caller) {
                         const OuterNames kNames{*unit_, pkg_provided_names_};
                         return caller == nullptr
                                    ? OuterSubroutineCalledIn(
                                          mod, gen_prefix_scopes_, call, kNames)
                                    : OuterSubroutineCalledBy(*caller, call,
                                                              kNames);
                       },
                   .writers_of_outer = [this](const ModuleItem& subroutine)
                       -> const std::vector<Writer>& {
                     return WritersOfOuter(subroutine);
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
    CheckInputPorts({.decl = *decl,
                     .mod = *mod,
                     .writers = writers,
                     .is_behind_handle = BehindHandleIn(*mod),
                     .names = names,
                     .diag = diag_});
  });
}

void Elaborator::JudgeWritersOf(const RtlirDesign& design) {
  const std::vector<Writer> kOfOuter = WritersOfOuterSubroutines();
  JudgeWriters(
      design, {.of_modules = writers_, .of_outer_subroutines = kOfOuter},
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
