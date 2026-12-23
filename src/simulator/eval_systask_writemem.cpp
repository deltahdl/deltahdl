#include <algorithm>
#include <fstream>
#include <iostream>
#include <ostream>
#include <string>
#include <vector>

#include "common/arena.h"
#include "common/format_conversion.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/assoc_index.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/evaluation.h"
#include "simulator/memory_selection.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {

static std::vector<AssocIndex> KeysWithin(const AssocArrayObject& assoc,
                                          const MemoryRange& range) {
  std::vector<AssocIndex> keys;
  for (const auto& element : assoc.int_data) {
    if (!range.Before(element.first) && !range.Past(element.first))
      keys.push_back(element.first);
  }
  if (range.down) std::ranges::reverse(keys);
  return keys;
}

void DumpMemory(const MemoryTask& task, const MemorySelection& selection,
                std::ostream& out) {
  const NamedMemory& memory = selection.memory;
  const MemoryRange& range = selection.range;
  MemoryWords words(task, memory);
  const WordVisitor kWrite = [&task, &out](const Expr* word) {
    out << FormatArg(EvalExpr(word, task.ctx, task.arena),
                     task.is_hex ? 'h' : 'b')
        << "\n";
    return true;
  };
  if (memory.assoc != nullptr) {
    for (const AssocIndex& key : KeysWithin(*memory.assoc, range)) {
      out << "@"
          << FormatValue(memory.IndexAt(key, task.arena),
                         FormatConversion{
                             .text = "%0h", .letter = 'h', .has_width = true})
          << "\n";
      words.Visit(key, kWrite);
    }
    return;
  }
  AssocIndex address =
      range.down ? std::min(range.start.value_or(memory.high), memory.high)
                 : std::max(range.start.value_or(memory.low), memory.low);
  while (memory.Holds(address, task.arena) && !range.Past(address)) {
    words.Visit(address, kWrite);
    address = address.Stepped(range.down);
  }
}

static void DumpToFile(const MemoryTask& task, const MemorySelection& selection,
                       const Expr& filename) {
  const std::string kPath = EvalStringArg(&filename, task.ctx, task.arena);
  std::ofstream out(kPath, std::ios::out | std::ios::trunc);
  if (out.is_open()) {
    DumpMemory(task, selection, out);
    return;
  }
  std::cerr << "WARNING: " << task.name << ": cannot open file: " << kPath
            << "\n";
}

Logic4Vec EvalWritemem(const Expr* expr, SimContext& ctx, Arena& arena) {
  return TransferMemory(*expr, ctx, arena, DumpToFile);
}

}  // namespace delta
