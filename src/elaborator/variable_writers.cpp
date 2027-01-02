#include "elaborator/variable_writers.h"

#include <cstdint>
#include <format>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/types.h"
#include "elaborator/class_property_driver_names.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/procedure_targets.h"
#include "elaborator/rtlir.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool AppendSteps(const Expr* path, const ScopeMap& constants,
                 std::vector<PathStep>& steps) {
  if (path->kind == ExprKind::kSelect) {
    if (!AppendSteps(path->base, constants, steps)) return false;
    const std::optional<int64_t> kIndex = ConstEvalInt(path->index, constants);
    steps.back().is_fixed &= kIndex.has_value() && path->index_end == nullptr;
    steps.back().selects += std::format("[{}]", kIndex.value_or(0));
    return true;
  }
  if (path->kind == ExprKind::kMemberAccess && !path->is_scope_resolution) {
    if (!AppendSteps(path->lhs, constants, steps)) return false;
    steps.push_back({.name = path->rhs->text});
    return true;
  }
  const bool kRooted = path->scope_prefix == kRootOfDesign;
  if (kRooted) steps.push_back({.name = kRootOfDesign});
  steps.push_back({.name = path->text});
  return path->kind == ExprKind::kIdentifier &&
         (kRooted || path->scope_prefix.empty());
}

std::vector<PathStep> PathOf(const Expr* target, const ScopeMap& constants) {
  std::vector<PathStep> steps;
  if (!AppendSteps(target, constants, steps)) steps.clear();
  return steps;
}

WriterKind KindOfProcedure(ModuleItemKind kind) {
  switch (kind) {
    case ModuleItemKind::kAlwaysCombBlock:
      return WriterKind::kAlwaysComb;
    case ModuleItemKind::kAlwaysLatchBlock:
      return WriterKind::kAlwaysLatch;
    case ModuleItemKind::kAlwaysFFBlock:
      return WriterKind::kAlwaysFF;
    default:
      return WriterKind::kProcedure;
  }
}

class WriterCollector {
 public:
  explicit WriterCollector(const WriterSources& sources) : sources_(sources) {
    for (const RtlirModuleInst& child : sources.mod.children) {
      if (child.gen_block_path.empty() && child.resolved != nullptr &&
          !child.resolved->is_checker)
        children_[child.item].push_back(&child);
    }
  }

  std::vector<Writer> Take(const std::vector<ModuleItem*>& items) {
    for (const ModuleItem* item : items) {
      AddContinuous(*item);
      AddInstances(*item);
      AddProcedures(*item);
    }
    return std::move(writers_);
  }

 private:
  void Add(Writer writer) {
    writer.written = sources_.names.WrittenPrefix(writer.target);
    if (writer.written.empty()) return;
    writer.driver = sources_.names.DriverPrefix(writer.target);
    writer.path = PathOf(writer.target, sources_.constants);
    writer.names_net =
        sources_.names_net(std::string_view(writer.written)
                               .substr(0, writer.written.find_first_of(".[")),
                           writer.loc);
    writers_.push_back(std::move(writer));
  }

  void AddContinuous(const ModuleItem& item) {
    if (item.kind == ModuleItemKind::kContAssign) {
      Add({.item = &item, .target = item.assign_lhs, .loc = item.loc});
    }
    if (item.kind != ModuleItemKind::kGateInst &&
        item.kind != ModuleItemKind::kUdpInst)
      return;
    for (const Expr* output : PrimitiveOutputTerminals(&item))
      Add({.item = &item, .target = output, .loc = item.loc});
  }

  void AddPorts(const RtlirModuleInst& inst, const ModuleItem& item) {
    for (const RtlirPortBinding& binding : inst.port_bindings) {
      const bool kOutput = binding.direction == Direction::kOutput;
      if (binding.connection == nullptr ||
          (!kOutput && binding.direction != Direction::kInout))
        continue;
      AddParts({.item = &item,
                .target = binding.connection,
                .loc = item.loc,
                .writes_variables = kOutput,
                .drives_outward =
                    binding.connection->kind == ExprKind::kIdentifier ||
                    sources_.drives_outward(inst, binding)});
    }
  }

  void AddParts(const Writer& connected) {
    const ExprKind kKind = connected.target->kind;
    if (kKind != ExprKind::kConcatenation &&
        kKind != ExprKind::kAssignmentPattern) {
      Add(connected);
      return;
    }
    for (const Expr* part : connected.target->elements) {
      Writer writer = connected;
      writer.target = part;
      AddParts(writer);
    }
  }

  void AddInstances(const ModuleItem& item) {
    const auto kInstances = children_.find(&item);
    if (kInstances == children_.end()) return;
    for (const RtlirModuleInst* inst : kInstances->second)
      AddPorts(*inst, item);
  }

  void AddProcedures(const ModuleItem& item) {
    WriterKind kind = WriterKind::kSubroutine;
    const DriverPrefixer kPrefixOf = [this](const Expr* target) {
      return sources_.names.WrittenPrefix(target);
    };
    const TargetSink kTake = [&](const std::string&, const Expr* target) {
      Add({.kind = kind,
           .item = &item,
           .target = target,
           .loc = target->range.start});
    };
    if (item.method_class.empty())
      ForEachTargetOfSubroutine(item, {kPrefixOf, kTake});
    if (!IsProceduralItemKind(item.kind)) return;
    kind = KindOfProcedure(item.kind);
    ForEachTargetIn(item.body, {kPrefixOf, kTake});
  }

  const WriterSources& sources_;
  std::unordered_map<const ModuleItem*, std::vector<const RtlirModuleInst*>>
      children_;
  std::vector<Writer> writers_;
};

}  // namespace

bool WritesAPart(const Writer& writer) {
  return writer.written.find_first_of(".[") != std::string::npos;
}

std::vector<Writer> WritersAmong(const std::vector<ModuleItem*>& items,
                                 const WriterSources& sources) {
  return WriterCollector(sources).Take(items);
}

}  // namespace delta
