#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_stmt.h"
#include "simulator/class_gc_roots.h"
#include "simulator/class_object.h"
#include "simulator/file_monitor.h"
#include "simulator/procedural_assertion.h"
#include "simulator/process.h"
#include "simulator/scheduler.h"
#include "simulator/scope.h"
#include "simulator/scope_hier_name.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_file_tables.h"
#include "simulator/sim_context_name_tables.h"
#include "simulator/sim_context_types.h"
#include "simulator/sva_engine_queues.h"
#include "simulator/sync_objects.h"
#include "simulator/variable.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"

namespace delta {

uint64_t SimContext::AllocateClassObject(ClassObject* obj) {
  uint64_t id = next_handle_id_++;
  obj->rng_seed = DrawSeedForChild();
  class_objects_[id] = obj;
  obj->handle = id;
  scheduler_.NoteClassObjectMade();
  return id;
}

ClassObject* SimContext::GetClassObject(uint64_t handle) const {
  if (handle == kNullClassHandle) return nullptr;
  auto it = class_objects_.find(handle);
  return (it != class_objects_.end()) ? it->second : nullptr;
}

namespace {

void ClearDeadWeakReferences(
    const std::unordered_set<WeakReference*>& weak_references,
    const std::unordered_set<uint64_t>& live) {
  for (auto* wr : weak_references) {
    if (wr->referent_handle != kNullClassHandle &&
        !live.count(wr->referent_handle)) {
      wr->Clear();
    }
  }
}

void SweepDeadObjects(
    const std::unordered_set<uint64_t>& live,
    std::unordered_map<uint64_t, ClassObject*>& class_objects) {
  for (auto it = class_objects.begin(); it != class_objects.end();) {
    if (!live.count(it->first)) {
      GetGlobalVpiContext().NoteObjectReclaimed(*it->second);
      it = class_objects.erase(it);
    } else {
      ++it;
    }
  }
}

const StructTypeInfo* LayoutOfVariable(const DeclaredNameTables& tables,
                                       std::string_view name) {
  const StructTypeInfo* layout = tables.GetDeclaredStructType(name);
  for (size_t open = name.rfind('[');
       layout == nullptr && open != std::string_view::npos &&
       name.ends_with(']');
       open = name.rfind('[')) {
    name = name.substr(0, open);
    layout = tables.GetDeclaredStructType(name);
  }
  return layout;
}

void MarkVariables(
    ClassGcMarker& mark, const DeclaredNameTables& tables,
    const std::unordered_map<std::string_view, Variable*>& variables) {
  for (const auto& [kName, kVar] : variables) {
    if (kVar->is_automatic) continue;
    mark.Var(kVar);
    const StructTypeInfo* layout = LayoutOfVariable(tables, kName);
    if (layout != nullptr) mark.Fields(kVar->value, *layout);
  }
}

void MarkStorage(
    ClassGcMarker& mark, const std::vector<Scope>& scopes,
    const std::unordered_map<std::string_view,
                             std::unordered_map<std::string_view, Variable*>>&
        static_frames,
    const std::vector<ClassObject*>& this_stack) {
  for (const Scope& scope : scopes) mark.InScope(scope);
  for (const auto& [kOwner, kFrame] : static_frames) {
    for (const auto& [kName, kVar] : kFrame) {
      if (!kVar->is_automatic) mark.Var(kVar);
    }
  }
  for (const ClassObject* obj : this_stack) {
    if (obj != nullptr) mark.Handle(obj->handle);
  }
}

void MarkProcesses(
    ClassGcMarker& mark, const Scheduler& scheduler,
    const Process* monitor_caller,
    const std::vector<std::unique_ptr<FileMonitor>>& file_monitors) {
  for (const Process* proc : scheduler.Threads()) mark.Stacks(*proc);
  for (const Process* proc : scheduler.Carriers()) mark.Stacks(*proc);
  mark.Caller(monitor_caller);
  for (const auto& monitor : file_monitors) mark.Caller(monitor->caller.get());
}

struct RunContainers {
  const std::unordered_map<std::string_view, QueueObject*>& queues;
  const std::unordered_map<std::string_view, AssocArrayObject*>& assocs;
  const std::unordered_map<std::string_view, MailboxObject*>& mailboxes;
  const std::vector<const MailboxObject*>& held_mailboxes;
  const std::unordered_map<std::string_view, ClassTypeInfo*>& class_types;
  const std::vector<QueueObject*>& dyn_members;
};

void MarkContainers(ClassGcMarker& mark, const RunContainers& run) {
  for (const auto& [kName, kQueue] : run.queues) mark.Queue(kQueue);
  for (const QueueObject* queue : run.dyn_members) mark.Queue(queue);
  for (const auto& [kName, kAssoc] : run.assocs) mark.Assoc(kAssoc);
  for (const auto& [kName, kMailbox] : run.mailboxes) mark.Mailbox(kMailbox);
  for (const MailboxObject* mailbox : run.held_mailboxes) {
    mark.Mailbox(mailbox);
  }
  for (const auto& [kName, kType] : run.class_types) {
    if (kType != nullptr) mark.Statics(*kType);
  }
}

using NamedVariables = std::unordered_map<std::string_view, Variable*>;

void CollectDesignating(
    const NamedVariables& variables,
    const std::unordered_map<std::string_view, std::string_view>& class_types,
    uint64_t handle, std::vector<Variable*>& designating) {
  for (const auto& [kName, kVar] : variables) {
    if (class_types.contains(kName) && kVar->value.ToUint64() == handle)
      designating.push_back(kVar);
  }
}

void CollectKeptDesignating(
    const std::unordered_map<std::string_view, NamedVariables>& frames,
    uint64_t handle, std::vector<Variable*>& designating) {
  constexpr uint32_t kHandleWidth = 64;
  for (const auto& [kOwner, kFrame] : frames) {
    for (const auto& [kName, kVar] : kFrame) {
      if (kVar->value.width == kHandleWidth && kVar->value.ToUint64() == handle)
        designating.push_back(kVar);
    }
  }
}

}  // namespace

void SimContext::NotifyClassHandleWatchers(uint64_t handle) {
  if (handle == kNullClassHandle) return;
  if (handle == class_watch_hold_) return;
  std::vector<Variable*> designating;
  CollectDesignating(variables_, var_class_types_, handle, designating);
  for (const Scope& scope : scope_stack_)
    CollectDesignating(scope.vars, scope.class_types, handle, designating);
  CollectKeptDesignating(static_frames_, handle, designating);
  for (Variable* var : designating) var->NotifyWatchers();
  if (auto* obj = GetClassObject(handle)) obj->NotifyWatchers();
}

void SimContext::CollectGarbage() {
  if (class_objects_.empty()) {
    scheduler_.NoteClassCollection(0);
    return;
  }

  std::unordered_set<uint64_t> live;
  ClassGcMarker mark(class_objects_, live);
  for (const WeakReference* wr : weak_references_)
    mark.Watch(wr->referent_handle);
  MarkVariables(mark, *this, variables_);
  MarkStorage(mark, scope_stack_, static_frames_, this_stack_);
  MarkProcesses(mark, scheduler_, monitor_caller_.get(), files_.monitors);
  MarkContainers(mark, {queues_, assoc_arrays_, mailboxes_, HeldMailboxes(),
                        class_types_, dyn_member_queues_});
  for (const auto& [kHandle, kCount] : scheduler_.PinnedHandles()) {
    mark.Handle(kHandle);
  }
  mark.Propagate();

  ClearDeadWeakReferences(weak_references_, live);
  SweepDeadObjects(live, class_objects_);
  scheduler_.NoteClassCollection(class_objects_.size());
}

void SimContext::RegisterWeakReference(WeakReference* wr) {
  weak_references_.insert(wr);
}

uint64_t SimContext::AllocateWeakReference(uint64_t referent_handle,
                                           Arena& arena) {
  auto* wr = arena.Create<WeakReference>();
  wr->referent_handle = referent_handle;
  uint64_t handle = next_handle_id_++;
  weak_ref_by_handle_[handle] = wr;
  RegisterWeakReference(wr);
  return handle;
}

WeakReference* SimContext::FindWeakReferenceByHandle(uint64_t handle) const {
  auto it = weak_ref_by_handle_.find(handle);
  return (it != weak_ref_by_handle_.end()) ? it->second : nullptr;
}

void SimContext::PushThis(ClassObject* obj) { this_stack_.push_back(obj); }

ClassObject* SimContext::SetConstraintCallerThis(ClassObject* obj) {
  ClassObject* previous = constraint_caller_this_;
  constraint_caller_this_ = obj;
  return previous;
}

void SimContext::PopThis() {
  if (!this_stack_.empty()) this_stack_.pop_back();
}

ClassObject* SimContext::CurrentThis() const {
  return this_stack_.empty() ? nullptr : this_stack_.back();
}

uint64_t SimContext::CurrentThisHandle() const {
  const ClassObject* self = CurrentThis();
  return self ? self->handle : kNullClassHandle;
}

uint64_t SimContext::RegisterProcessHandle(Process* proc) {
  for (auto& [kId, p] : process_handles_) {
    if (p == proc) return kId;
  }
  uint64_t id = next_handle_id_++;
  process_handles_[id] = proc;
  return id;
}

Process* SimContext::FindProcessByHandle(uint64_t handle) const {
  auto it = process_handles_.find(handle);
  return it != process_handles_.end() ? it->second : nullptr;
}

static uint32_t ViolationTypeBit(CaseQualifier qual) {
  switch (qual) {
    case CaseQualifier::kUnique0:
      return static_cast<uint32_t>(AssertionTypeBit::kUnique0);
    case CaseQualifier::kPriority:
      return static_cast<uint32_t>(AssertionTypeBit::kPriority);
    default:
      return static_cast<uint32_t>(AssertionTypeBit::kUnique);
  }
}

void SimContext::AddPendingViolation(SourceLoc loc, std::string msg,
                                     Subclause subclause, CaseQualifier qual) {
  uint32_t type_bit = ViolationTypeBit(qual);
  std::string scope =
      assert_controls_.NamesScopes() ? ScopeHierName(*this) : std::string();
  if (!assert_controls_.StatusOf({type_bit, 0, scope, {}}).checking) return;
  if (current_process_) {
    current_process_->pending_violations.push_back(
        {loc, std::move(msg), subclause.Text(), type_bit, std::move(scope)});

    auto* ev = scheduler_.GetEventPool().Acquire();
    Process* proc = current_process_;
    ev->callback = [this, proc]() {
      for (auto& v : proc->pending_violations) {
        diag_.Warning(v.loc, std::move(v.msg), Subclause(v.subclause));
      }
      proc->pending_violations.clear();
    };
    scheduler_.ScheduleEvent(scheduler_.CurrentTime(), Region::kObserved, ev);
  } else {
    diag_.Warning(loc, std::move(msg), subclause);
  }
}

void SimContext::FlushPendingViolations() {
  current_process_->pending_violations.clear();
}

void SimContext::FlushPendingDeferredReports() {
  current_process_->deferred_report_generation++;
  FlushProceduralAssertionQueue(*current_process_);
  current_process_->cancelled_deferred_labels.clear();
}

uint64_t SimContext::CurrentDeferredReportGeneration() const {
  return current_process_ ? current_process_->deferred_report_generation : 0;
}

}  // namespace delta
