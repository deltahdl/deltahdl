#pragma once

#include <cstdint>
#include <vector>

namespace delta {

struct ClassObject;
struct Expr;
struct QueueObject;
class SimContext;
class Arena;

enum class IndexedKind : uint8_t { kQueue, kArray, kAssoc };

struct InvalidIndex {
  const Expr* index = nullptr;
  IndexedKind kind = IndexedKind::kArray;
  bool unknown = false;
};

struct MissingElementQueue {
  QueueObject* holder = nullptr;
  QueueObject* queue = nullptr;
  InvalidIndex at = {};
  bool appends = false;
};

IndexedKind IndexedKindOf(const QueueObject& queue);

QueueObject* WrittenElementQueue(const Expr* sel, SimContext& ctx, Arena& arena,
                                 std::vector<MissingElementQueue>& missing,
                                 ClassObject*& owner);

}  // namespace delta
