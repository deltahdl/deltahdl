#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <iosfwd>
#include <optional>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "simulator/assoc_index.h"

namespace delta {

class Arena;
struct AssocArrayObject;
struct EnumTypeInfo;
struct Expr;
class SimContext;

struct MemoryTask {
  SimContext& ctx;
  Arena& arena;
  std::string_view name;
  SourceLoc loc;
  bool is_hex;
  Subclause clause;
  Subclause index_clause;
};

MemoryTask MemoryTaskOf(const Expr& call, SimContext& ctx, Arena& arena);

struct NamedMemory {
  Expr* array = nullptr;
  const AssocArrayObject* assoc = nullptr;
  AssocIndex low;
  AssocIndex high;
  bool is_slice = false;
  bool is_wildcard = false;
  bool is_index_signed = true;
  uint32_t index_width = 32;
  uint32_t width = 0;
  bool is_4state = false;
  const EnumTypeInfo* enumeration = nullptr;

  Logic4Vec IndexAt(const AssocIndex& address, Arena& arena) const;
  bool Holds(const AssocIndex& address, Arena& arena) const;
  AssocIndex AddressOfArgument(const Logic4Vec& value) const;
  AssocIndex AddressInText(const Logic4Vec& value) const;
};

struct MemoryRange {
  std::optional<AssocIndex> start;
  std::optional<AssocIndex> finish;
  bool down = false;

  bool Before(const AssocIndex& address) const;
  bool Past(const AssocIndex& address) const;
};

struct MemoryRequest {
  Expr* memory = nullptr;
  const Expr* start = nullptr;
  const Expr* finish = nullptr;
};

MemoryRequest MemoryRequestOf(const Expr& call, size_t memory_at);

struct MemorySelection {
  NamedMemory memory;
  MemoryRange range;
};

std::optional<MemorySelection> SelectMemory(const MemoryTask& task,
                                            const MemoryRequest& request);

using MemoryTransfer = std::function<void(
    const MemoryTask&, const MemorySelection&, const Expr& filename)>;

Logic4Vec TransferMemory(const Expr& call, SimContext& ctx, Arena& arena,
                         const MemoryTransfer& transfer);

using WordVisitor = std::function<bool(const Expr*)>;

class MemoryWords {
 public:
  MemoryWords(const MemoryTask& task, const NamedMemory& memory);
  ~MemoryWords();
  MemoryWords(const MemoryWords&) = delete;
  MemoryWords& operator=(const MemoryWords&) = delete;
  MemoryWords(MemoryWords&&) = delete;
  MemoryWords& operator=(MemoryWords&&) = delete;

  bool HasInnerDimensions() const { return levels_.size() > 1; }

  bool Visit(const AssocIndex& address, const WordVisitor& visit);

 private:
  struct Level {
    Expr* select;
    Expr* index;
  };

  const MemoryTask& task_;
  const NamedMemory& memory_;
  std::vector<Level> levels_;

  void AddLevel(Expr* array);
  void Point(size_t level, const Logic4Vec& index);
  void PointWithin(size_t level, int64_t index);
  bool VisitWithin(size_t level, const WordVisitor& visit);
};

void LoadMemory(const MemoryTask& task, const MemorySelection& selection,
                std::string_view text);

void DumpMemory(const MemoryTask& task, const MemorySelection& selection,
                std::ostream& out);

}  // namespace delta
