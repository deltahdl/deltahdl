#pragma once

#include <cstdint>
#include <functional>
#include <map>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace delta {

struct AssertionStepDetail {
  std::vector<std::string> matched_exprs;
  int state_from = 0;
  int state_to = 0;
};

struct AssertionAttemptInfo {
  uint64_t attempt_start_time = 0;
  std::string fail_expr;
  AssertionStepDetail step;
};

struct AssertionCallbackArgs {
  int reason = 0;
  uint64_t cb_time = 0;
  std::string assertion;
  const AssertionAttemptInfo* info = nullptr;
  void* user_data = nullptr;
};

using AssertionPlacedCallback =
    std::function<void(const AssertionCallbackArgs&)>;

using AssertionCallbackHandle = uint64_t;

std::string AssertionKey(std::string_view scope, std::string_view name,
                         uint32_t line, uint32_t column);

struct AssertionControlTarget {
  uint32_t type_bit = 0;
  uint32_t directive_bit = 0;
  std::string scope;
  std::string full_name;
};

class AssertionApi {
 public:
  static bool IsAssertionCallbackReason(int reason);

  static bool IsReasonValidForHandle(int reason, int handle_type);

  static bool ReasonCarriesAttemptInfo(int reason);

  static bool IsValidFailingStep(const AssertionStepDetail& step);

  AssertionCallbackHandle PlaceAssertionCallback(int reason,
                                                 std::string_view assertion,
                                                 int handle_type,
                                                 AssertionPlacedCallback cb,
                                                 void* user_data);

  bool RemoveAssertionCallback(AssertionCallbackHandle handle);

  uint32_t PlacedCallbackCount() const;

  uint32_t DeliverAssertionEvent(std::string_view assertion, int reason,
                                 uint64_t cb_time,
                                 const AssertionAttemptInfo& info);

  bool SysControl(int control);

  static bool IsAssertionStatementHandle(int vpi_type);

  bool Control(int control, std::string_view assertion);

  bool ControlAttempt(int control, std::string_view assertion,
                      uint64_t attempt_start_time);

  bool ControlStep(int control, std::string_view assertion,
                   uint64_t attempt_start_time, int step_control);

  bool AssertionStepEnabled(std::string_view assertion,
                            uint64_t attempt_start_time) const;

  void NoteAssertionAttemptStarted(std::string_view assertion,
                                   uint64_t attempt_start_time);

  static constexpr uint32_t kNoStep = UINT32_MAX;
  uint32_t TakeAttemptStep(std::string_view assertion,
                           uint64_t attempt_start_time);

  bool AssertionsStarted() const { return started_; }
  bool SysEnded() const { return ended_; }

  void NoteControlTarget(std::string_view assertion,
                         AssertionControlTarget target);
  const std::map<std::string, AssertionControlTarget, std::less<>>&
  ControlTargets() const {
    return control_targets_;
  }

 private:
  struct PlacedCb {
    AssertionCallbackHandle handle = 0;
    int reason = 0;
    std::string assertion;
    AssertionPlacedCallback cb;
    void* user_data = nullptr;
  };
  std::vector<PlacedCb> placed_callbacks_;
  std::map<std::string, AssertionControlTarget, std::less<>> control_targets_;
  AssertionCallbackHandle next_callback_handle_ = 1;

  bool started_ = true;
  bool locked_ = false;
  bool ended_ = false;

  struct AttemptControlState {
    bool started = false;
    bool step_enabled = false;
    uint32_t steps = 0;
  };
  struct AssertionControlState {
    bool locked = false;
    std::unordered_map<uint64_t, AttemptControlState> attempts;
  };
  std::unordered_map<std::string, AssertionControlState> assertion_state_;
  AssertionControlState& StateFor(std::string_view assertion);
  bool SystemRefusesControl() const { return locked_ || ended_; }
  const AssertionControlState* FindState(std::string_view assertion) const;
};

AssertionApi& GetGlobalAssertionApi();

}  // namespace delta
