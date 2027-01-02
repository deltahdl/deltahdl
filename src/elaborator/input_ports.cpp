#include "elaborator/input_ports.h"

#include <format>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/class_property_driver_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/operand_bits.h"
#include "elaborator/overlapping_elements.h"
#include "elaborator/procedure_targets.h"
#include "elaborator/rtlir.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct InputPart {
  std::string element;
  std::string written;
  SourceLoc loc;
  const RtlirPort* port;
  bool is_whole;
};

struct AssignedPart {
  std::string element;
  std::string written;
  SourceLoc loc;
  const Expr* target;
  bool is_judged_with_whole_inputs;
};

std::unordered_set<std::string_view> NetsDeclaredIn(const RtlirModule& mod) {
  std::unordered_set<std::string_view> nets;
  for (const auto& net : mod.nets) nets.insert(net.name);
  for (const auto& port : mod.ports) {
    if (port.is_explicit_named || port.net_type == NetType::kNone) continue;
    nets.insert(port.port_expr == nullptr
                    ? port.name
                    : RootOfOperand(port.port_expr)->text);
  }
  for (const auto& variable : mod.variables) nets.erase(variable.name);
  return nets;
}

class InputPortJudge {
 public:
  explicit InputPortJudge(const InputPortCheck& check)
      : check_(check), nets_(NetsDeclaredIn(check.mod)) {}

  void JudgeSharedParts() const {
    const std::vector<InputPart> kParts = ConnectedParts();
    std::vector<WrittenElement> elements;
    elements.reserve(kParts.size());
    for (const InputPart& part : kParts)
      elements.push_back({part.element, true});
    for (const ElementPair& pair : OverlappingElements(elements)) {
      const InputPart& second = kParts[pair.second];
      if (kParts[pair.first].port == second.port) continue;
      check_.diag.ErrorOnce(
          second.loc,
          std::format("more than one input port assigns '{}'", second.written),
          Subclause("6.5"));
    }
  }

  void JudgeAssignments() const {
    const std::vector<InputPart> kInputs = DeclaredInputs();
    const std::vector<AssignedPart> kAssigned = AssignedParts();
    std::vector<WrittenElement> elements;
    elements.reserve(kInputs.size() + kAssigned.size());
    for (const InputPart& input : kInputs)
      elements.push_back({input.element, true});
    for (const AssignedPart& part : kAssigned)
      elements.push_back({part.element, false});
    for (const ElementPair& pair : OverlappingElements(elements)) {
      if (pair.second >= kInputs.size())
        JudgePair(kInputs[pair.first], kAssigned[pair.second - kInputs.size()]);
    }
  }

 private:
  void JudgePair(const InputPart& input, const AssignedPart& assigned) const {
    if ((input.is_whole && !assigned.is_judged_with_whole_inputs) ||
        check_.is_behind_handle(*assigned.target))
      return;
    check_.diag.ErrorOnce(
        assigned.loc,
        std::format("'{}' is assigned by an input port and cannot be the "
                    "target of an assignment",
                    assigned.written),
        Subclause("6.5"));
  }

  void AddParts(const Expr* expr, const RtlirPort& port,
                std::vector<InputPart>& parts) const {
    for (const Expr* part : expr->elements) AddParts(part, port, parts);
    std::string element = check_.names.DriverPrefix(expr);
    if (element.empty() || nets_.contains(RootOfOperand(expr)->text)) return;
    parts.push_back({.element = std::move(element),
                     .written = check_.names.WrittenPrefix(expr),
                     .loc = port.loc,
                     .port = &port,
                     .is_whole = expr->kind == ExprKind::kIdentifier});
  }

  void AddWhole(std::string_view name, SourceLoc loc, const RtlirPort* port,
                std::vector<InputPart>& parts) const {
    if (nets_.contains(name)) return;
    parts.push_back({.element = std::string(name),
                     .written = std::string(name),
                     .loc = loc,
                     .port = port,
                     .is_whole = true});
  }

  void AddPort(const RtlirPort& port, std::vector<InputPart>& parts) const {
    if (port.port_expr != nullptr) {
      AddParts(port.port_expr, port, parts);
    } else if (!port.is_explicit_named) {
      AddWhole(port.name, port.loc, &port, parts);
    }
  }

  std::vector<InputPart> ConnectedParts() const {
    std::vector<InputPart> parts;
    for (const RtlirPort& port : check_.mod.ports) {
      if (port.direction == Direction::kInput) AddPort(port, parts);
    }
    return parts;
  }

  std::vector<InputPart> DeclaredInputs() const {
    std::vector<InputPart> inputs;
    for (const RtlirPort& port : check_.mod.ports) {
      if (port.direction != Direction::kInput) continue;
      if (port.port_expr == nullptr || !check_.decl.is_non_ansi_ports) {
        AddPort(port, inputs);
      } else if (port.port_expr->kind == ExprKind::kSelect) {
        AddWhole(RootOfOperand(port.port_expr)->text, port.loc, nullptr,
                 inputs);
      }
    }
    for (const PortDecl& port : check_.decl.port_expr_objects) {
      if (port.direction == Direction::kInput)
        AddWhole(port.name, port.loc, nullptr, inputs);
    }
    return inputs;
  }

  std::vector<AssignedPart> AssignedParts() const {
    std::vector<AssignedPart> parts;
    for (const Writer& writer : check_.writers) {
      if (writer.kind != WriterKind::kContinuous || !writer.writes_variables)
        continue;
      parts.push_back({.element = writer.driver,
                       .written = writer.written,
                       .loc = writer.loc,
                       .target = writer.target,
                       .is_judged_with_whole_inputs = WritesAPart(writer)});
    }
    const DriverPrefixer kElementOf = [this](const Expr* target) {
      return check_.names.DriverPrefix(target);
    };
    const TargetSink kTake = [&](const std::string& element,
                                 const Expr* target) {
      parts.push_back({.element = element,
                       .written = check_.names.WrittenPrefix(target),
                       .loc = target->range.start,
                       .target = target,
                       .is_judged_with_whole_inputs = false});
    };
    for (const ModuleItem* item : check_.decl.items) {
      if (IsProceduralItemKind(item->kind))
        ForEachTargetIn(item->body, {kElementOf, kTake});
    }
    return parts;
  }

  const InputPortCheck& check_;
  std::unordered_set<std::string_view> nets_;
};

}  // namespace

void CheckInputPorts(const InputPortCheck& check) {
  const InputPortJudge kJudge(check);
  kJudge.JudgeSharedParts();
  kJudge.JudgeAssignments();
}

}  // namespace delta
