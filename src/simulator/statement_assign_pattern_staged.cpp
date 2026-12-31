#include <cstdint>
#include <string>
#include <string_view>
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

void EmptyLike(const QueueObject& target, QueueObject& queue) {
  queue = target;
  queue.elements.clear();
  queue.element_ids.clear();
  queue.element_queues.clear();
}

StagedLeaf StageLeaf(const std::string& target_name,
                     const std::string& staged_name, uint32_t elem_width,
                     SimContext& ctx, Arena& arena) {
  Variable* target = ctx.FindVariable(target_name);
  Variable* leaf = ctx.CreateLocalVariable(
      *arena.Create<std::string>(staged_name), elem_width, target->is_signed);
  leaf->is_4state = target->is_4state;
  leaf->is_string = target->is_string;
  leaf->is_real = target->is_real;
  return StagedLeaf{.target = target, .staged = leaf};
}

std::vector<StagedLeaf> StageArray(std::string_view arr_name,
                                   const ArrayInfo& info, SimContext& ctx,
                                   Arena& arena) {
  std::vector<StagedLeaf> staged;
  ctx.RegisterArrayInScope(kStagedPattern, info);
  const uint32_t kCount = ArrayElementCount(info);
  staged.reserve(kCount);
  for (uint32_t k = 0; k < kCount; ++k) {
    const std::string kSuffix = ArrayElementSuffixAt(info, k);
    staged.push_back(StageLeaf(std::string(arr_name) + kSuffix,
                               std::string(kStagedPattern) + kSuffix,
                               info.elem_width, ctx, arena));
  }
  return staged;
}

void InstallStagedQueue(QueueObject& target, const QueueObject& staged) {
  const uint32_t kGeneration = target.generation;
  target = staged;
  target.generation = kGeneration + 1;
}

void InstallStagedArray(const std::vector<StagedLeaf>& staged) {
  for (const StagedLeaf& leaf : staged) {
    if (leaf.target->is_forced) continue;
    leaf.target->value = leaf.staged->value;
    leaf.target->NotifyWatchers();
  }
}

}  // namespace

void AssignPatternToArray(std::string_view arr_name, const ArrayInfo& info,
                          const Expr* rhs, SimContext& ctx, Arena& arena) {
  const StructTypeInfo* layout = StructLayoutOfName(arr_name, ctx);
  ctx.PushScope();
  const std::vector<StagedLeaf> kStaged =
      StageArray(arr_name, info, ctx, arena);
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
