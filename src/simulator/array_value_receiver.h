#pragma once

#include <optional>

#include "simulator/eval_call_result.h"

namespace delta {

class Arena;
class SimContext;
struct Expr;

bool IsUnnamedArray(const Expr* value, SimContext& ctx);

class ArrayValueReceiver {
 public:
  ArrayValueReceiver(const Expr* call, SimContext& ctx, Arena& arena);
  ~ArrayValueReceiver();
  ArrayValueReceiver(const ArrayValueReceiver&) = delete;
  ArrayValueReceiver& operator=(const ArrayValueReceiver&) = delete;

  const Expr* Call() const { return call_; }

 private:
  const Expr* Settled(const Expr* value);
  const Expr* Held(const Expr* value);

  SimContext& ctx_;
  Arena& arena_;
  const Expr* call_;
  bool scoped_ = false;
  std::optional<CallResultReceiverScope> settled_call_;
};

}  // namespace delta
