#include "simulator/class_gc_roots.h"

#include <bit>
#include <cstdint>
#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/types.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/process.h"
#include "simulator/scheduler.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/sync_objects.h"
#include "simulator/variable.h"

namespace delta {

namespace {

uint64_t WindowAt(const Logic4Vec& value, uint32_t at) {
  const Logic4Word* word = value.words + at / 64;
  const uint32_t kShift = at % 64;
  if (kShift == 0) return word->aval;
  return word->aval >> kShift | word[1].aval << (64 - kShift);
}

static_assert(kClassHandleMark >> 63U == 0);

uint64_t MarksStartingIn(const Logic4Vec& value, uint32_t word) {
  const uint64_t kHere = value.words[word].aval;
  const uint64_t kNext =
      word + 1 < value.nwords ? value.words[word + 1].aval : ~uint64_t{0};
  uint64_t found = ~uint64_t{0};
  for (uint32_t bit = 0; found != 0 && kClassHandleMarkAt + bit < 64; ++bit) {
    const uint64_t kBits = kHere >> bit | kNext << 1U << (63 - bit);
    const uint64_t kMark = kClassHandleMark >> (kClassHandleMarkAt + bit);
    found &= (kMark & 1U) != 0 ? kBits : ~kBits;
  }
  return found;
}

template <typename Visit>
void ForEachClassHandle(const Logic4Vec& value, Visit visit) {
  for (uint32_t word = 0; word < value.nwords; ++word) {
    for (uint64_t found = MarksStartingIn(value, word); found != 0;
         found &= found - 1) {
      const uint32_t kAt =
          word * 64 + static_cast<uint32_t>(std::countr_zero(found));
      if (kAt >= kClassHandleMarkAt)
        visit(WindowAt(value, kAt - kClassHandleMarkAt));
    }
  }
}

}  // namespace

ClassGcMarker::ClassGcMarker(
    const std::unordered_map<uint64_t, ClassObject*>& objects,
    std::unordered_set<uint64_t>& live)
    : objects_(objects), live_(live) {}

void ClassGcMarker::Watch(uint64_t referent) {
  if (referent != kNullClassHandle && !objects_.contains(referent))
    built_ins_.insert(referent);
}

void ClassGcMarker::Handle(uint64_t handle) {
  if (built_ins_.contains(handle)) live_.insert(handle);
  if (handle == kNullClassHandle || !objects_.contains(handle)) return;
  if (live_.insert(handle).second) pending_.push_back(handle);
}

void ClassGcMarker::Value(const Logic4Vec& value) {
  ForEachClassHandle(value, [this](uint64_t handle) { Handle(handle); });
}

void ClassGcMarker::Var(const Variable* var) {
  if (var == nullptr) return;
  Value(var->value);
  if (var->has_pending_nba) Value(var->pending_nba);
  for (const Variable::HeldPart& part : var->held_parts) {
    Caller(part.scope.get());
  }
  Caller(var->assign_cont_scope.get());
}

void ClassGcMarker::Queue(const QueueObject* queue) {
  if (queue == nullptr) return;
  for (const Logic4Vec& element : queue->elements) Value(element);
  for (const auto& [kKey, kNested] : queue->element_queues) Queue(kNested);
}

void ClassGcMarker::Assoc(const AssocArrayObject* assoc) {
  if (assoc == nullptr) return;
  for (const auto& [kKey, kElement] : assoc->int_data) {
    Handle(static_cast<uint64_t>(kKey.Low()));
    Value(kElement);
  }
  for (const auto& [kKey, kElement] : assoc->str_data) Value(kElement);
  Value(assoc->default_value);
  for (const auto& [kKey, kNested] : assoc->int_element_queues) Queue(kNested);
  for (const auto& [kKey, kNested] : assoc->str_element_queues) Queue(kNested);
  Queue(assoc->default_element_queue);
  Assoc(assoc->default_element_assoc);
  for (const auto& [kKey, kNested] : assoc->int_element_assocs) Assoc(kNested);
  for (const auto& [kKey, kNested] : assoc->str_element_assocs) Assoc(kNested);
}

void ClassGcMarker::Mailbox(const MailboxObject* mailbox) {
  if (mailbox == nullptr) return;
  for (const Logic4Snapshot& message : mailbox->messages) Value(message.Get());
}

void ClassGcMarker::InScope(const Scope& scope) {
  for (const auto& [kName, kVar] : scope.vars) Var(kVar);
  for (const auto& [kName, kQueue] : scope.queues) Queue(kQueue);
  for (const auto& [kName, kAssoc] : scope.assoc_arrays) Assoc(kAssoc);
}

void ClassGcMarker::Stacks(const Process& proc) {
  if (proc.sv_state == ProcessState::kFinished ||
      proc.sv_state == ProcessState::kKilled) {
    return;
  }
  if (!proc.outlives_frames) {
    for (const Scope& scope : proc.saved_scope_stack) InScope(scope);
  }
  for (const ClassObject* obj : proc.saved_this_stack) {
    if (obj != nullptr) Handle(obj->handle);
  }
}

void ClassGcMarker::Caller(const Process* caller) {
  if (caller != nullptr) Stacks(*caller);
}

void ClassGcMarker::Statics(const ClassTypeInfo& type) {
  for (const auto& [kName, kValue] : type.static_properties) Value(kValue);
  for (const auto& [kName, kQueue] : type.static_queue_properties)
    Queue(kQueue);
  for (const auto& [kName, kAssoc] : type.static_assoc_properties)
    Assoc(kAssoc);
  for (const auto& [kName, kMailbox] : type.static_mailbox_properties) {
    Mailbox(kMailbox);
  }
}

void ClassGcMarker::Object(const ClassObject& obj) {
  for (const auto& [kName, kValue] : obj.properties) Value(kValue);
  for (const auto& [kName, kQueue] : obj.queue_properties) Queue(kQueue);
  for (const auto& [kName, kAssoc] : obj.assoc_properties) Assoc(kAssoc);
  for (const auto& [kName, kMailbox] : obj.mailbox_properties)
    Mailbox(kMailbox);
  for (const auto& [kName, kCell] : obj.ref_cells) Var(kCell.var);
}

void ClassGcMarker::Propagate() {
  while (!pending_.empty()) {
    const uint64_t kHandle = pending_.back();
    pending_.pop_back();
    Object(*objects_.at(kHandle));
  }
}

namespace {

void AddObjectHandles(SimContext& ctx, const Logic4Vec& value,
                      std::vector<uint64_t>& handles) {
  ForEachClassHandle(value, [&ctx, &handles](uint64_t handle) {
    if (ctx.GetClassObject(handle) != nullptr) handles.push_back(handle);
  });
}

std::shared_ptr<void> PinHandles(Scheduler& scheduler,
                                 std::vector<uint64_t> handles) {
  if (handles.empty()) return nullptr;
  for (uint64_t handle : handles) scheduler.PinHandle(handle);
  return {nullptr, [&scheduler, handles = std::move(handles)](void*) {
            for (uint64_t handle : handles) scheduler.UnpinHandle(handle);
          }};
}

}  // namespace

std::shared_ptr<void> PinClassHandles(SimContext& ctx, const Logic4Vec& value) {
  std::vector<uint64_t> handles;
  AddObjectHandles(ctx, value, handles);
  return PinHandles(ctx.GetScheduler(), std::move(handles));
}

PinnedValue PinValue(SimContext& ctx, const Logic4Vec& value) {
  return {.value = value, .pin = PinClassHandles(ctx, value)};
}

void PinEventHandles(Event& event, SimContext& ctx,
                     const std::vector<Logic4Vec>& values,
                     const ClassObject* target) {
  std::vector<uint64_t> handles;
  for (const Logic4Vec& value : values) AddObjectHandles(ctx, value, handles);
  if (target != nullptr) handles.push_back(target->handle);
  if (handles.empty()) return;
  std::shared_ptr<void> pin =
      PinHandles(ctx.GetScheduler(), std::move(handles));
  event.callback = [pin, run = std::move(event.callback)]() { run(); };
}

}  // namespace delta
