#include "simulator/statement_assign_nonblocking_array.h"

#include <cstdint>
#include <functional>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/class_gc_roots.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/evaluation.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/stmt_exec_internal.h"
#include "simulator/variable.h"

namespace delta {

using WatcherList = std::vector<std::function<bool()>>;
using SlotMap = std::unordered_map<std::string, Logic4Vec>;
using QueueMap = std::unordered_map<std::string, QueueObject*>;

struct HeldVariable {
  Variable* var = nullptr;
  Logic4Vec before = {};
  Logic4Vec after = {};
  WatcherList watchers = {};
  decltype(Variable::toggle) toggle = nullptr;
  std::shared_ptr<bool> written = nullptr;
  bool install = false;
  bool was_forced = false;
};

struct HeldQueue {
  QueueObject* queue = nullptr;
  QueueObject* before = nullptr;
  QueueObject* after = nullptr;
};

struct HeldSlots {
  SlotMap* map = nullptr;
  std::string prefix = {};
  SlotMap before = {};
  SlotMap after = {};
};

struct HeldQueueKeys {
  QueueMap* map = nullptr;
  std::unordered_set<std::string> before = {};
  std::vector<std::pair<std::string, QueueObject*>> added = {};
};

struct HeldArray {
  std::vector<HeldVariable> vars = {};
  std::vector<HeldQueue> queues = {};
  HeldSlots slots = {};
  HeldQueueKeys queue_keys = {};
  ClassObject* obj = nullptr;
  const ClassTypeInfo* static_owner = nullptr;
  WatcherList static_watchers = {};
  bool whole = false;
  bool performed = false;
};

static const Expr* SelectedArray(const Expr* lhs, uint32_t& depth) {
  depth = 0;
  while (lhs->kind == ExprKind::kSelect) {
    ++depth;
    lhs = lhs->base;
  }
  return lhs;
}

static std::string_view ArrayKeyOf(const Expr* root, Arena& arena) {
  if (root->kind == ExprKind::kIdentifier) return root->text;
  if (root->kind == ExprKind::kMemberAccess) return ArrayRootKey(root, arena);
  return {};
}

static bool SelectLeavesArray(const Expr* lhs, uint32_t depth,
                              const ArrayInfo& info) {
  if (info.is_dynamic) return depth == 0;
  const uint32_t kDims = info.dim_sizes.empty()
                             ? 1U
                             : static_cast<uint32_t>(info.dim_sizes.size());
  if (depth < kDims) return true;
  return depth == kDims &&
         (lhs->index_end != nullptr || info.elements_are_queues);
}

static void HoldVariable(Variable* var, HeldArray& held, Arena& arena) {
  if (var == nullptr) return;
  auto written = std::make_shared<bool>(false);
  held.vars.push_back(HeldVariable{.var = var,
                                   .before = OwnRhsWords(var->value, arena),
                                   .after = {},
                                   .watchers = std::move(var->watchers),
                                   .toggle = var->toggle,
                                   .written = written,
                                   .install = false,
                                   .was_forced = var->is_forced});
  var->is_forced = false;
  var->toggle = nullptr;
  var->watchers.clear();
  var->watchers.emplace_back([written]() {
    *written = true;
    return false;
  });
}

static QueueObject* CopyQueueDeep(const QueueObject& q, Arena& arena) {
  auto* copy = arena.Create<QueueObject>(q);
  for (Logic4Vec& value : copy->elements) value = OwnRhsWords(value, arena);
  for (auto& entry : copy->element_queues)
    entry.second = CopyQueueDeep(*entry.second, arena);
  return copy;
}

static void HoldQueue(QueueObject* queue, HeldArray& held, Arena& arena) {
  if (queue == nullptr) return;
  held.queues.push_back(HeldQueue{.queue = queue,
                                  .before = CopyQueueDeep(*queue, arena),
                                  .after = nullptr});
}

enum class ModuleHold : uint8_t { kNone, kElement, kHeld };

static ModuleHold HoldModuleArray(const Expr* lhs, HeldArray& held,
                                  SimContext& ctx, Arena& arena) {
  uint32_t depth = 0;
  const std::string_view kKey = ArrayKeyOf(SelectedArray(lhs, depth), arena);
  if (kKey.empty()) return ModuleHold::kNone;
  const ArrayInfo* info = ctx.FindArrayInfo(kKey);
  QueueObject* queue = ctx.FindQueue(kKey);
  if (info == nullptr && queue == nullptr) return ModuleHold::kNone;
  const bool kLeavesArray =
      info != nullptr ? SelectLeavesArray(lhs, depth, *info) : depth == 0;
  if (!kLeavesArray) return ModuleHold::kElement;
  held.whole = depth == 0;
  HoldVariable(ctx.FindVariable(kKey), held, arena);
  HoldQueue(queue, held, arena);
  if (info == nullptr || info->is_dynamic) return ModuleHold::kHeld;
  const uint32_t kCount = ArrayElementCount(*info);
  for (uint32_t k = 0; k < kCount; ++k) {
    const std::string kName =
        std::string(kKey) + ArrayElementSuffixAt(*info, k);
    HoldVariable(ctx.FindVariable(kName), held, arena);
    HoldQueue(ctx.FindQueue(kName), held, arena);
  }
  return ModuleHold::kHeld;
}

static bool InPrefix(std::string_view key, std::string_view prefix) {
  if (!key.starts_with(prefix)) return false;
  const std::string_view kRest = key.substr(prefix.size());
  return kRest.starts_with('[') || kRest == ".size";
}

static SlotMap PrefixedSlots(const SlotMap& map, std::string_view prefix,
                             Arena& arena) {
  SlotMap out;
  for (const auto& [kKey, kValue] : map) {
    if (InPrefix(kKey, prefix)) out[kKey] = OwnRhsWords(kValue, arena);
  }
  return out;
}

static void HoldPrefixedQueues(QueueMap& queues, std::string_view prefix,
                               HeldArray& held, Arena& arena) {
  held.queue_keys.map = &queues;
  for (const auto& [kKey, kQueue] : queues) {
    if (!InPrefix(kKey, prefix)) continue;
    held.queue_keys.before.insert(kKey);
    HoldQueue(kQueue, held, arena);
  }
}

static void HoldClassSlots(const ClassArrayRef& ref, HeldArray& held,
                           Arena& arena) {
  std::string prefix =
      ref.path.empty() ? std::string(ref.prop->name) : ref.path;
  if (ref.static_owner != nullptr) {
    held.static_owner = ref.static_owner;
    held.slots.map = &ref.static_owner->static_properties;
    HoldPrefixedQueues(ref.static_owner->static_queue_properties, prefix, held,
                       arena);
  } else {
    held.obj = ref.obj;
    held.slots.map = &ref.obj->properties;
    HoldPrefixedQueues(ref.obj->queue_properties, prefix, held, arena);
  }
  held.slots.before = PrefixedSlots(*held.slots.map, prefix, arena);
  held.slots.prefix = std::move(prefix);
}

static bool HoldClassArray(const Expr* lhs, HeldArray& held, SimContext& ctx,
                           Arena& arena) {
  uint32_t depth = 0;
  if (SelectedArray(lhs, depth)->kind == ExprKind::kIdentifier &&
      ctx.CurrentThis() == nullptr && ctx.CurrentMethodClass() == nullptr)
    return false;
  ClassArrayRef ref;
  if (ResolveClassArray(lhs, ctx, arena, ref)) {
    HoldClassSlots(ref, held, arena);
    return true;
  }
  ClassObject* owner = nullptr;
  QueueObject* queue = FindQueueOfBase(lhs, ctx, arena, &owner);
  if (queue == nullptr) return false;
  HoldQueue(queue, held, arena);
  held.obj = owner;
  held.static_owner = StaticQueuePropertyClass(lhs, ctx);
  return true;
}

static void ReplaceSlots(SlotMap& map, std::string_view prefix,
                         const SlotMap& values) {
  std::erase_if(map, [prefix](const auto& entry) {
    return InPrefix(entry.first, prefix);
  });
  for (const auto& [kKey, kValue] : values) map[kKey] = kValue;
}

static void SettleVariables(HeldArray& held, Arena& arena) {
  for (HeldVariable& h : held.vars) {
    h.install = held.whole || *h.written;
    if (h.install) h.after = OwnRhsWords(h.var->value, arena);
    h.var->value = h.before;
    h.var->watchers = std::move(h.watchers);
    h.var->toggle = h.toggle;
    h.var->is_forced = h.was_forced;
  }
}

static void SettleQueues(HeldArray& held, Arena& arena) {
  for (HeldQueue& h : held.queues) {
    const bool kMoved = h.queue->generation != h.before->generation;
    if (held.whole || kMoved) h.after = CopyQueueDeep(*h.queue, arena);
    if (kMoved) *h.queue = *h.before;
  }
}

static void SettleAddedQueues(HeldArray& held, Arena& arena) {
  HeldQueueKeys& keys = held.queue_keys;
  if (keys.map == nullptr) return;
  for (auto it = keys.map->begin(); it != keys.map->end();) {
    if (InPrefix(it->first, held.slots.prefix) &&
        !keys.before.contains(it->first)) {
      keys.added.emplace_back(it->first, CopyQueueDeep(*it->second, arena));
      it = keys.map->erase(it);
    } else {
      ++it;
    }
  }
}

static void SettleSlots(HeldArray& held, Arena& arena) {
  HeldSlots& slots = held.slots;
  if (slots.map == nullptr) return;
  slots.after = PrefixedSlots(*slots.map, slots.prefix, arena);
  ReplaceSlots(*slots.map, slots.prefix, slots.before);
}

static uint64_t ErrorsSoFar(SimContext& ctx) {
  return uint64_t{ctx.GetDiag().ErrorCount()} +
         ctx.GetDiag().SuppressedErrorCount();
}

static void RunHeld(const Stmt* stmt, HeldArray& held, SimContext& ctx,
                    Arena& arena) {
  if (held.static_owner != nullptr)
    held.static_watchers = std::move(held.static_owner->static_watchers);
  const uint64_t kOuter = ctx.SwapClassWatchHold(
      held.obj != nullptr ? held.obj->handle : kNullClassHandle);
  const uint64_t kErrors = ErrorsSoFar(ctx);
  ExecImmediateBlockingAssign(stmt, ctx, arena);
  held.performed = ErrorsSoFar(ctx) == kErrors;
  ctx.SwapClassWatchHold(kOuter);
  if (held.static_owner != nullptr)
    held.static_owner->static_watchers = std::move(held.static_watchers);
  SettleVariables(held, arena);
  SettleQueues(held, arena);
  SettleAddedQueues(held, arena);
  SettleSlots(held, arena);
}

std::shared_ptr<HeldArray> HoldArrayAssign(const Stmt* stmt, SimContext& ctx,
                                           Arena& arena) {
  HeldArray held;
  const ModuleHold kModule = HoldModuleArray(stmt->lhs, held, ctx, arena);
  if (kModule == ModuleHold::kElement) return nullptr;
  if (kModule == ModuleHold::kNone) {
    if (!HoldClassArray(stmt->lhs, held, ctx, arena)) return nullptr;
    held.whole = true;
  }
  RunHeld(stmt, held, ctx, arena);
  return std::make_shared<HeldArray>(std::move(held));
}

static void InstallQueue(QueueObject& queue, const QueueObject& value) {
  const uint32_t kGeneration = queue.generation;
  queue = value;
  queue.generation = kGeneration + 1;
}

static void InstallAddedQueues(const HeldQueueKeys& keys) {
  for (const auto& [kKey, kQueue] : keys.added) {
    QueueObject*& slot = (*keys.map)[kKey];
    if (slot == nullptr) {
      slot = kQueue;
    } else {
      InstallQueue(*slot, *kQueue);
    }
  }
}

static void InstallHeld(const HeldArray& held, SimContext& ctx) {
  if (!held.performed) return;
  for (const HeldVariable& h : held.vars) {
    if (!h.install || h.var->is_forced) continue;
    h.var->value = h.after;
    h.var->NotifyWatchers();
  }
  for (const HeldQueue& h : held.queues) {
    if (h.after != nullptr) InstallQueue(*h.queue, *h.after);
  }
  InstallAddedQueues(held.queue_keys);
  if (held.slots.map != nullptr)
    ReplaceSlots(*held.slots.map, held.slots.prefix, held.slots.after);
  if (held.obj != nullptr) ctx.NotifyClassHandleWatchers(held.obj->handle);
  if (held.static_owner != nullptr) held.static_owner->NotifyStaticWatchers();
}

static void AppendQueueValues(const QueueObject* queue,
                              std::vector<Logic4Vec>& values) {
  if (queue == nullptr) return;
  values.insert(values.end(), queue->elements.begin(), queue->elements.end());
}

static std::vector<Logic4Vec> HeldValues(const HeldArray& held) {
  std::vector<Logic4Vec> values;
  values.reserve(held.vars.size() + held.slots.after.size());
  for (const HeldVariable& h : held.vars) values.push_back(h.after);
  for (const HeldQueue& h : held.queues) AppendQueueValues(h.after, values);
  for (const auto& [kKey, kQueue] : held.queue_keys.added)
    AppendQueueValues(kQueue, values);
  for (const auto& [kKey, kValue] : held.slots.after) values.push_back(kValue);
  return values;
}

Event* ArrayUpdateEvent(std::shared_ptr<HeldArray> held, SimContext& ctx) {
  auto* event = ctx.GetScheduler().GetEventPool().Acquire();
  event->kind = EventKind::kUpdate;
  const std::vector<Logic4Vec> kValues = HeldValues(*held);
  const ClassObject* target = held->obj;
  event->callback = [held = std::move(held), &ctx]() {
    InstallHeld(*held, ctx);
  };
  PinEventHandles(*event, ctx, kValues, target);
  return event;
}

}  // namespace delta
