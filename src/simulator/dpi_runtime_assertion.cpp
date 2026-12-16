#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "simulator/assertion_api.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"

namespace delta {

AssertionApi& GetGlobalAssertionApi() {
  return GetGlobalVpiContext().Assertions();
}

namespace {

bool IsStepReason(int reason) {
  return reason == cbAssertionStepSuccess || reason == cbAssertionStepFailure;
}

}  // namespace

std::string AssertionKey(std::string_view scope, std::string_view name,
                         uint32_t line, uint32_t column) {
  std::string key(scope);
  if (!key.empty()) key += '.';
  if (!name.empty()) return key.append(name);
  return key + "@" + std::to_string(line) + ":" + std::to_string(column);
}

bool AssertionApi::IsAssertionCallbackReason(int reason) {
  switch (reason) {
    case cbAssertionStart:
    case cbAssertionSuccess:
    case cbAssertionVacuousSuccess:
    case cbAssertionDisabledEvaluation:
    case cbAssertionFailure:
    case cbAssertionStepSuccess:
    case cbAssertionStepFailure:
    case cbAssertionLock:
    case cbAssertionUnlock:
    case cbAssertionDisable:
    case cbAssertionEnable:
    case cbAssertionReset:
    case cbAssertionKill:
    case cbAssertionDisablePassAction:
    case cbAssertionEnablePassAction:
    case cbAssertionDisableFailAction:
    case cbAssertionEnableFailAction:
    case cbAssertionDisableVacuousAction:
    case cbAssertionEnableNonvacuousAction:
      return true;
    default:
      return false;
  }
}

bool AssertionApi::IsReasonValidForHandle(int reason, int handle_type) {
  if (!IsAssertionCallbackReason(reason)) return false;
  if (IsAssertionStatementHandle(handle_type)) return true;
  if (handle_type == vpiSequenceInst || handle_type == vpiPropertyInst) {
    return reason == cbAssertionStart || reason == cbAssertionSuccess ||
           reason == cbAssertionFailure;
  }
  return false;
}

bool AssertionApi::ReasonCarriesAttemptInfo(int reason) {
  switch (reason) {
    case cbAssertionLock:
    case cbAssertionUnlock:
    case cbAssertionDisable:
    case cbAssertionEnable:
    case cbAssertionReset:
    case cbAssertionKill:
    case cbAssertionDisablePassAction:
    case cbAssertionEnablePassAction:
    case cbAssertionDisableFailAction:
    case cbAssertionEnableFailAction:
    case cbAssertionDisableVacuousAction:
    case cbAssertionEnableNonvacuousAction:
      return false;
    default:
      return true;
  }
}

bool AssertionApi::IsValidFailingStep(const AssertionStepDetail& step) {
  return !step.matched_exprs.empty();
}

AssertionCallbackHandle AssertionApi::PlaceAssertionCallback(
    int reason, std::string_view assertion, int handle_type,
    AssertionPlacedCallback cb, void* user_data) {
  if (assertion.empty()) return 0;
  if (!IsReasonValidForHandle(reason, handle_type)) return 0;

  AssertionCallbackHandle handle = next_callback_handle_++;
  placed_callbacks_.push_back(
      {handle, reason, std::string(assertion), std::move(cb), user_data});
  return handle;
}

bool AssertionApi::RemoveAssertionCallback(AssertionCallbackHandle handle) {
  if (handle == 0) return false;
  auto before = placed_callbacks_.size();
  std::erase_if(placed_callbacks_,
                [handle](const PlacedCb& e) { return e.handle == handle; });
  return placed_callbacks_.size() != before;
}

void AssertionApi::NoteControlTarget(std::string_view assertion,
                                     AssertionControlTarget target) {
  control_targets_.insert_or_assign(std::string(assertion), std::move(target));
}

uint32_t AssertionApi::PlacedCallbackCount() const {
  return static_cast<uint32_t>(placed_callbacks_.size());
}

uint32_t AssertionApi::DeliverAssertionEvent(std::string_view assertion,
                                             int reason, uint64_t cb_time,
                                             const AssertionAttemptInfo& info) {
  if (reason == cbAssertionStepFailure && !IsValidFailingStep(info.step)) {
    return 0;
  }

  AssertionCallbackArgs args;
  args.reason = reason;
  args.cb_time = cb_time;
  args.assertion = std::string(assertion);
  args.user_data = nullptr;
  const AssertionAttemptInfo* info_ptr =
      ReasonCarriesAttemptInfo(reason) ? &info : nullptr;
  args.info = info_ptr;

  uint32_t fired = 0;
  for (auto& entry : placed_callbacks_) {
    if (std::string_view(entry.assertion) != assertion) continue;
    bool matches = IsStepReason(entry.reason) ? IsStepReason(reason)
                                              : entry.reason == reason;
    if (!matches) continue;
    args.user_data = entry.user_data;
    entry.cb(args);
    ++fired;
  }
  return fired;
}

bool AssertionApi::SysControl(int control) {
  if (ended_) return false;
  if (locked_ && control != vpiAssertionSysUnlock) return false;

  switch (control) {
    case vpiAssertionSysReset:
      started_ = true;
      std::erase_if(placed_callbacks_, [](const PlacedCb& placed) {
        return IsStepReason(placed.reason);
      });
      return true;
    case vpiAssertionSysOff:
    case vpiAssertionSysKill:
      started_ = false;
      return true;
    case vpiAssertionSysLock:
      locked_ = true;
      return true;
    case vpiAssertionSysUnlock:
      locked_ = false;
      return true;
    case vpiAssertionSysOn:
      started_ = true;
      return true;
    case vpiAssertionSysEnd:
      started_ = false;
      ended_ = true;
      placed_callbacks_.clear();
      return true;
    case vpiAssertionSysDisablePassAction:
    case vpiAssertionSysEnablePassAction:
    case vpiAssertionSysDisableFailAction:
    case vpiAssertionSysEnableFailAction:
    case vpiAssertionSysDisableVacuousAction:
    case vpiAssertionSysEnableNonvacuousAction:
      return true;
    default:
      return false;
  }
}

bool AssertionApi::IsAssertionStatementHandle(int vpi_type) {
  switch (vpi_type) {
    case vpiAssert:
    case vpiAssume:
    case vpiCover:
    case vpiRestrict:
    case vpiImmediateAssert:
    case vpiImmediateAssume:
    case vpiImmediateCover:
      return true;
    default:
      return false;
  }
}

AssertionApi::AssertionControlState& AssertionApi::StateFor(
    std::string_view assertion) {
  return assertion_state_[std::string(assertion)];
}

const AssertionApi::AssertionControlState* AssertionApi::FindState(
    std::string_view assertion) const {
  auto it = assertion_state_.find(std::string(assertion));
  return it == assertion_state_.end() ? nullptr : &it->second;
}

bool AssertionApi::Control(int control, std::string_view assertion) {
  if (assertion.empty() || SystemRefusesControl()) return false;
  AssertionControlState& s = StateFor(assertion);
  if (s.locked && control != vpiAssertionUnlock) return false;

  switch (control) {
    case vpiAssertionReset:
      s.attempts.clear();
      return true;
    case vpiAssertionLock:
      s.locked = true;
      return true;
    case vpiAssertionUnlock:
      s.locked = false;
      return true;
    case vpiAssertionDisable:
    case vpiAssertionEnable:
    case vpiAssertionDisablePassAction:
    case vpiAssertionEnablePassAction:
    case vpiAssertionDisableFailAction:
    case vpiAssertionEnableFailAction:
    case vpiAssertionDisableVacuousAction:
    case vpiAssertionEnableNonvacuousAction:
      return true;
    default:
      return false;
  }
}

bool AssertionApi::ControlAttempt(int control, std::string_view assertion,
                                  uint64_t attempt_start_time) {
  if (assertion.empty() || SystemRefusesControl()) return false;
  AssertionControlState& s = StateFor(assertion);
  if (s.locked && control != vpiAssertionUnlock) return false;

  switch (control) {
    case vpiAssertionKill:
      s.attempts.erase(attempt_start_time);
      return true;
    case vpiAssertionDisableStep: {
      auto it = s.attempts.find(attempt_start_time);
      if (it != s.attempts.end()) it->second.step_enabled = false;
      return true;
    }
    default:
      return false;
  }
}

bool AssertionApi::ControlStep(int control, std::string_view assertion,
                               uint64_t attempt_start_time, int step_control) {
  if (assertion.empty() || SystemRefusesControl()) return false;
  if (step_control != vpiAssertionClockSteps) return false;
  AssertionControlState& s = StateFor(assertion);
  if (s.locked && control != vpiAssertionUnlock) return false;

  switch (control) {
    case vpiAssertionEnableStep: {
      AttemptControlState& att = s.attempts[attempt_start_time];
      if (!att.started) att.step_enabled = true;
      return true;
    }
    default:
      return false;
  }
}

bool AssertionApi::AssertionStepEnabled(std::string_view assertion,
                                        uint64_t attempt_start_time) const {
  const AssertionControlState* s = FindState(assertion);
  if (!s) return false;
  auto it = s->attempts.find(attempt_start_time);
  return it != s->attempts.end() && it->second.step_enabled;
}

void AssertionApi::NoteAssertionAttemptStarted(std::string_view assertion,
                                               uint64_t attempt_start_time) {
  if (assertion.empty()) return;
  StateFor(assertion).attempts[attempt_start_time].started = true;
}

uint32_t AssertionApi::TakeAttemptStep(std::string_view assertion,
                                       uint64_t attempt_start_time) {
  auto state = assertion_state_.find(std::string(assertion));
  if (state == assertion_state_.end()) return kNoStep;
  auto it = state->second.attempts.find(attempt_start_time);
  if (it == state->second.attempts.end() || !it->second.started ||
      !it->second.step_enabled) {
    return kNoStep;
  }
  return it->second.steps++;
}

}  // namespace delta
