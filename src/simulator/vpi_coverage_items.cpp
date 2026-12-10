#include "simulator/vpi_coverage_items.h"

#include <optional>
#include <string>

#include "simulator/assertion_coverage.h"
#include "simulator/code_coverage.h"
#include "simulator/coverage_control.h"
#include "simulator/fsm_coverage.h"
#include "simulator/statement_coverage.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/toggle_coverage.h"
#include "simulator/vpi_assertion_cb.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_coverage.h"
#include "simulator/vpi_design_attach_build.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_model_helpers1.h"
#include "simulator/vpi_model_helpers3.h"
#include "simulator/vpi_object.h"

namespace delta {

namespace {

std::optional<int> EntityProperty(int property, CoverageHandleKind kind,
                                  const EntityCoverage& entities) {
  switch (property) {
    case vpiCovered:
      return static_cast<int>(CoveredEntityCount(entities));
    case vpiCoveredCount:
      return static_cast<int>(CoveredCount(entities));
    case vpiCoveredMax:
      return static_cast<int>(CoveredMax(kind, entities));
    default:
      return std::nullopt;
  }
}

int AssertionProperty(int property, const AssertionCoverageCounters& c) {
  if (property == vpiCovered) return AssertionCovered(c) ? 1 : 0;
  if (property == vpiCoveredCount) {
    return static_cast<int>(AssertSuccessCovered(c));
  }
  if (property == vpiCoveredMax) {
    return static_cast<int>(CoveredMax(CoverageHandleKind::kAssertion, {}));
  }
  return static_cast<int>(AssertionStatusQuery(
      CoveragePropertyFromVpi(property).value_or(CoverageProperty::kCovered),
      c));
}

bool IsItemCoverageProperty(int property) {
  switch (property) {
    case vpiCovered:
    case vpiCoveredCount:
    case vpiCoveredMax:
    case vpiAssertAttemptCovered:
    case vpiAssertSuccessCovered:
    case vpiAssertVacuousSuccessCovered:
    case vpiAssertDisableCovered:
    case vpiAssertKillCovered:
    case vpiAssertFailureCovered:
      return true;
    default:
      return false;
  }
}

const VpiStmtObjects::key_type* StatementOf(const VpiObject* obj,
                                            const VpiStmtObjects& stmts) {
  for (const auto& [kKey, kHeld] : stmts) {
    if (kHeld == obj) return &kKey;
  }
  return nullptr;
}

bool IsCountedSignal(const VpiObject* obj, const CodeCoverage& code) {
  return obj->var != nullptr && code.toggles.contains(obj->var) &&
         !VpiIsBitObjectType(obj->type);
}

std::string InstanceScopeOf(VpiObject* obj) {
  const VpiObject* inst = VpiInstanceOf(obj);
  return inst != nullptr ? inst->full_name : std::string();
}

}  // namespace

std::optional<int> VpiItemCoverage(VpiObject* obj, int property,
                                   const VpiStmtObjects& stmts,
                                   CoverageControlState& cov) {
  if (!IsItemCoverageProperty(property)) return std::nullopt;
  CodeCoverage& code = cov.Code();
  auto fsm = code.fsm_handles.find(obj);
  if (fsm != code.fsm_handles.end()) {
    return EntityProperty(property,
                          fsm->second.state ? CoverageHandleKind::kFsmState
                                            : CoverageHandleKind::kAggregate,
                          FsmHandleCoverage(fsm->second, cov));
  }
  if (VpiIsAssertionType(obj->type)) {
    return AssertionProperty(property,
                             AssertionTallies(VpiAssertionKeyOf(*obj), cov));
  }
  if (const auto* stmt = StatementOf(obj, stmts)) {
    return EntityProperty(
        property, CoverageHandleKind::kAggregate,
        StatementHandleCoverage(stmt->first, stmt->second, cov));
  }
  if (IsCountedSignal(obj, code)) {
    return EntityProperty(
        property, CoverageHandleKind::kAggregate,
        SignalToggleCoverage(obj->var, InstanceScopeOf(obj), cov));
  }
  return std::nullopt;
}

bool TryResolveFsmRelation(int type, VpiObject* ref, VpiObject*& out) {
  if (type != vpiFsmStateExpression) return false;
  const auto& handles =
      GetGlobalVpiContext().GetCoverageControlState().Code().fsm_handles;
  auto found = handles.find(ref);
  out = found != handles.end() ? found->second.state_expression : nullptr;
  return true;
}

int VpiControlAssertionCoverage(CoverageControl control, int coverage_type,
                                VpiObject& assertion,
                                CoverageControlState& cov) {
  if (coverage_type != vpiAssertCoverage) {
    return static_cast<int>(CoverageStatus::kError);
  }
  return static_cast<int>(ControlAssertionCoverage(
      control, VpiAssertionKeyOf(assertion), InstanceScopeOf(&assertion), cov));
}

}  // namespace delta
