#pragma once

#include <vector>

namespace delta {

struct Expr;
class SimContext;
class Arena;

class HeldIndexes {
 public:
  explicit HeldIndexes(SimContext& ctx) : ctx_(ctx) {}
  ~HeldIndexes() { Release(); }
  HeldIndexes(const HeldIndexes&) = delete;
  HeldIndexes& operator=(const HeldIndexes&) = delete;

  void HoldAlong(const Expr* read, Arena& arena);
  void Release();

 private:
  void Hold(const Expr* select, const Expr* index, Arena& arena);

  SimContext& ctx_;
  std::vector<const Expr*> held_;
};

}  // namespace delta
