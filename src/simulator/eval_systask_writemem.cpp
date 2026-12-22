#include <algorithm>
#include <fstream>
#include <iostream>
#include <optional>
#include <ostream>
#include <string>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/assoc_index.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/evaluation.h"
#include "simulator/memory_selection.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"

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
      out << "@" << FormatDisplay("%0h", {memory.IndexAt(key, task.arena)})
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

Logic4Vec EvalWritemem(const Expr* expr, SimContext& ctx, Arena& arena) {
  const MemoryTask kTask = MemoryTaskOf(*expr, ctx, arena);
  const LhsIndexPin kPin(expr->args[1], ctx, arena);
  const std::optional<MemorySelection> kSelection =
      SelectMemory(kTask, MemoryRequestOf(*expr, 1));
  if (!kSelection.has_value()) return MakeLogic4VecVal(arena, 1, 0);

  const std::string kFilename = EvalStringArg(expr->args[0], ctx, arena);
  std::ofstream out(kFilename, std::ios::out | std::ios::trunc);
  if (out.is_open()) {
    DumpMemory(kTask, *kSelection, out);
  } else {
    std::cerr << "WARNING: " << kTask.name
              << ": cannot open file: " << kFilename << "\n";
  }
  return MakeLogic4VecVal(arena, 1, 0);
}

}  // namespace delta
