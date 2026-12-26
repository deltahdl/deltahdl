#include "simulator/class_gc_roots.h"

#include <cstdint>
#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/types.h"
#include "parser/ast_type.h"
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
  const uint32_t kWord = at / 64;
  const uint32_t kShift = at % 64;
  if (kWord >= value.nwords) return 0;
  uint64_t window = value.words[kWord].aval >> kShift;
  if (kShift != 0 && kWord + 1 < value.nwords) {
    window |= value.words[kWord + 1].aval << (64 - kShift);
  }
  return window;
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

void ClassGcMarker::Words(const Logic4Vec& value) {
  for (uint32_t i = 0; i < value.nwords; ++i) Handle(value.words[i].aval);
}

void ClassGcMarker::Fields(const Logic4Vec& value, const StructTypeInfo& layout,
                           uint32_t base) {
  for (const StructFieldInfo& field : layout.fields) {
    const uint32_t kAt = base + field.bit_offset;
    if (field.nested != nullptr) {
      Fields(value, *field.nested, kAt);
    } else if (field.type_kind == DataTypeKind::kNamed) {
      Handle(WindowAt(value, kAt));
    }
  }
}

void ClassGcMarker::Var(const Variable* var) {
  if (var == nullptr) return;
  Words(var->value);
  if (var->has_pending_nba) Words(var->pending_nba);
  for (const Variable::HeldPart& part : var->held_parts) {
    Caller(part.scope.get());
  }
  Caller(var->assign_cont_scope.get());
}

void ClassGcMarker::Queue(const QueueObject* queue) {
  if (queue == nullptr) return;
  for (const Logic4Vec& element : queue->elements) Words(element);
  for (const auto& [kKey, kNested] : queue->element_queues) Queue(kNested);
}

void ClassGcMarker::Assoc(const AssocArrayObject* assoc) {
  if (assoc == nullptr) return;
  for (const auto& [kKey, kElement] : assoc->int_data) {
    Handle(static_cast<uint64_t>(kKey.Low()));
    Words(kElement);
  }
  for (const auto& [kKey, kElement] : assoc->str_data) Words(kElement);
  Words(assoc->default_value);
  for (const auto& [kKey, kNested] : assoc->int_element_queues) Queue(kNested);
  for (const auto& [kKey, kNested] : assoc->str_element_queues) Queue(kNested);
  Queue(assoc->default_element_queue);
  Assoc(assoc->default_element_assoc);
  for (const auto& [kKey, kNested] : assoc->int_element_assocs) Assoc(kNested);
  for (const auto& [kKey, kNested] : assoc->str_element_assocs) Assoc(kNested);
}

void ClassGcMarker::Mailbox(const MailboxObject* mailbox) {
  if (mailbox == nullptr) return;
  for (const Logic4Snapshot& message : mailbox->messages) Words(message.Get());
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
  for (const auto& [kName, kValue] : type.static_properties) Words(kValue);
  for (const auto& [kName, kQueue] : type.static_queue_properties)
    Queue(kQueue);
  for (const auto& [kName, kAssoc] : type.static_assoc_properties)
    Assoc(kAssoc);
  for (const auto& [kName, kMailbox] : type.static_mailbox_properties) {
    Mailbox(kMailbox);
  }
}

void ClassGcMarker::Object(const ClassObject& obj) {
  for (const auto& [kName, kValue] : obj.properties) Words(kValue);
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
  for (uint32_t i = 0; i < value.nwords; ++i) {
    if (ctx.GetClassObject(value.words[i].aval) != nullptr) {
      handles.push_back(value.words[i].aval);
    }
  }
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
