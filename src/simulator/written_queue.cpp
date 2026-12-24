#include "simulator/written_queue.h"

#include <algorithm>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "parser/ast_expr.h"
#include "simulator/element_queue_select.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/evaluation.h"
#include "simulator/queue_bound.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {

void WarnWriteIgnored(const InvalidIndex& at, SimContext& ctx) {
  if (at.kind == IndexedKind::kAssoc) {
    ctx.GetDiag().Warning(at.index->range.start,
                          "associative array index contains x/z",
                          Subclause("7.8.6"));
    return;
  }
  if (at.kind == IndexedKind::kQueue) {
    ctx.GetDiag().Warning(at.index->range.start,
                          at.unknown ? "queue write index contains x/z"
                                     : "queue write index out of bounds",
                          Subclause("7.10.1"));
    return;
  }
  ctx.GetDiag().Warning(at.index->range.start,
                        at.unknown ? "array write index contains x/z"
                                   : "array write index out of bounds",
                        Subclause("7.4.5"));
}

WrittenQueue::WrittenQueue(const Expr* target, SimContext& ctx, Arena& arena)
    : target_(target), ctx_(&ctx), arena_(&arena) {
  if (target->kind != ExprKind::kSelect) {
    queue_ = FindWrittenQueueOfBase(target, ctx, arena, &owner_);
    return;
  }
  queue_ = WrittenElementQueue(target, ctx, arena, missing_, owner_);
  if (queue_ == nullptr) return;
  const auto kInvalid = std::ranges::find_if(
      missing_, [](const MissingElementQueue& row) { return !row.appends; });
  if (kInvalid == missing_.end()) return;
  ignored_ = true;
  WarnWriteIgnored(kInvalid->at, ctx);
}

static void AppendRow(const MissingElementQueue& row, SimContext& ctx,
                      Arena& arena) {
  QueueObject* holder = row.holder;
  holder->elements.push_back(NonexistentQueueElement(holder, arena));
  holder->AllocateIdsForAppended();
  holder->element_queues[holder->element_ids.back()] = row.queue;
  ++holder->generation;
  EnforceQueueBound(holder, "indexed write", row.at.index->range.start, ctx);
}

void WrittenQueue::Keep() const {
  if (ignored_) return;
  for (const MissingElementQueue& row : missing_)
    AppendRow(row, *ctx_, *arena_);
  AnnounceQueueChange(target_, owner_, *ctx_);
}

}  // namespace delta
