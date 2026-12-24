#pragma once

#include <vector>

#include "simulator/element_queue_select.h"

namespace delta {

struct ClassObject;
struct Expr;
struct QueueObject;
class SimContext;
class Arena;

void WarnWriteIgnored(const InvalidIndex& at, SimContext& ctx);

class WrittenQueue {
 public:
  WrittenQueue(const Expr* target, SimContext& ctx, Arena& arena);

  QueueObject* Get() const { return queue_; }
  bool IsIgnored() const { return ignored_; }
  void Keep() const;

 private:
  const Expr* target_;
  SimContext* ctx_;
  Arena* arena_;
  QueueObject* queue_ = nullptr;
  ClassObject* owner_ = nullptr;
  std::vector<MissingElementQueue> missing_;
  bool ignored_ = false;
};

}  // namespace delta
