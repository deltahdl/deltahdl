#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

namespace {

constexpr std::string_view kStagedPattern = " pattern";

struct StagedLeaf {
  Variable* target = nullptr;
  Variable* staged = nullptr;
};

struct StagedQueue {
  QueueObject* target = nullptr;
  QueueObject* staged = nullptr;
};

struct StagedArray {
  std::vector<StagedLeaf> leaves;
  std::vector<StagedQueue> queues;
};

void EmptyLike(const QueueObject& target, QueueObject& queue) {
  queue = target;
  queue.elements.clear();
  queue.element_ids.clear();
  queue.element_queues.clear();
  queue.element_drives.clear();
}

std::optional<StagedLeaf> StageLeaf(const std::string& target_name,
                                    const std::string& staged_name,
                                    uint32_t elem_width, SimContext& ctx,
                                    Arena& arena) {
  Variable* target = ctx.FindVariable(target_name);
  if (target == nullptr) return std::nullopt;
  Variable* leaf = ctx.CreateLocalVariable(
      *arena.Create<std::string>(staged_name), elem_width, target->is_signed);
  leaf->is_4state = target->is_4state;
  return StagedLeaf{.target = target, .staged = leaf};
}

void StageQueue(const std::string& target_name, const std::string& staged_name,
                StagedArray& staged, SimContext& ctx, Arena& arena) {
  QueueObject* target = ctx.FindQueue(target_name);
  if (target == nullptr) return;
  QueueObject* queue =
      ctx.CreateQueue(*arena.Create<std::string>(staged_name),
                      target->elem_width, target->max_size, target->is_4state);
  EmptyLike(*target, *queue);
  staged.queues.push_back(StagedQueue{.target = target, .staged = queue});
}

StagedArray StageArray(std::string_view arr_name, const ArrayInfo& info,
                       SimContext& ctx, Arena& arena) {
  StagedArray staged;
  ctx.RegisterArrayInScope(kStagedPattern, info);
  const uint32_t kCount = ArrayElementCount(info);
  for (uint32_t k = 0; k < kCount; ++k) {
    const std::string kSuffix = ArrayElementSuffixAt(info, k);
    const std::string kTarget = std::string(arr_name) + kSuffix;
    const std::string kStaged = std::string(kStagedPattern) + kSuffix;
    if (info.elements_are_queues) {
      StageQueue(kTarget, kStaged, staged, ctx, arena);
    } else if (std::optional<StagedLeaf> leaf =
                   StageLeaf(kTarget, kStaged, info.elem_width, ctx, arena)) {
      staged.leaves.push_back(*leaf);
    }
  }
  return staged;
}

void InstallStagedQueue(QueueObject& target, const QueueObject& staged) {
  const uint32_t kGeneration = target.generation;
  std::map<uint64_t, ElementDrive> drives = std::move(target.element_drives);
  target = staged;
  target.element_drives = std::move(drives);
  target.generation = kGeneration + 1;
}

void InstallStagedArray(const StagedArray& staged) {
  for (const StagedLeaf& leaf : staged.leaves) {
    leaf.target->value = leaf.staged->value;
    leaf.target->NotifyWatchers();
  }
  for (const StagedQueue& queue : staged.queues)
    InstallStagedQueue(*queue.target, *queue.staged);
}

}  // namespace

void AssignPatternToArray(std::string_view arr_name, const ArrayInfo& info,
                          const Expr* rhs, SimContext& ctx, Arena& arena) {
  const StructTypeInfo* layout = StructLayoutOfName(arr_name, ctx);
  ctx.PushScope();
  const StagedArray kStaged = StageArray(arr_name, info, ctx, arena);
  DistributePatternWithLayout(
      {.name = kStagedPattern, .info = info, .layout = layout}, rhs, ctx,
      arena);
  ctx.PopScope();
  InstallStagedArray(kStaged);
}

void AssignPatternToElementQueues(const ElementQueueArray& dst, const Expr* rhs,
                                  SimContext& ctx, Arena& arena) {
  std::vector<StagedQueue> staged;
  const ElementQueueLookup kStaged =
      [&dst, &staged, &arena](const std::string& name) -> QueueObject* {
    QueueObject* target = dst.queue_at(name);
    if (target == nullptr) return nullptr;
    auto* queue = arena.Create<QueueObject>();
    EmptyLike(*target, *queue);
    staged.push_back(StagedQueue{.target = target, .staged = queue});
    return queue;
  };
  DistributePatternToElementQueues(
      {.name = dst.name, .info = dst.info, .queue_at = kStaged}, rhs, ctx,
      arena);
  for (const StagedQueue& queue : staged)
    InstallStagedQueue(*queue.target, *queue.staged);
}

}  // namespace delta
