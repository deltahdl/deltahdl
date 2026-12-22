#include <algorithm>
#include <cstddef>
#include <format>
#include <optional>
#include <span>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/memory_selection.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

static constexpr size_t kFirstDataString = 3;

static void ReportSreadmemCall(const MemoryTask& task, std::string_view fault) {
  task.ctx.GetDiag().Error(task.loc, std::format("{} {}", task.name, fault),
                           Subclause("D.14"));
}

static bool IsStringLiteral(const Expr* argument) {
  return argument != nullptr && argument->kind == ExprKind::kStringLiteral;
}

Logic4Vec EvalSreadmem(const Expr* expr, SimContext& ctx, Arena& arena) {
  const MemoryTask kTask = MemoryTaskOf(*expr, ctx, arena);
  const std::span<Expr* const> kArguments(expr->args);
  if (kArguments.size() <= kFirstDataString ||
      std::ranges::contains(kArguments.first(kFirstDataString), nullptr)) {
    ReportSreadmemCall(kTask,
                       "takes a memory name, a start address, a finish "
                       "address, and one or more strings, and this call has "
                       "fewer");
    return MakeLogic4VecVal(arena, 1, 0);
  }
  const auto kData = kArguments.subspan(kFirstDataString);
  if (!std::ranges::all_of(kData, IsStringLiteral)) {
    ReportSreadmemCall(kTask,
                       "takes each data argument as a string literal, and this "
                       "one is not");
    return MakeLogic4VecVal(arena, 1, 0);
  }
  std::string text;
  for (const Expr* data : kData) text += EvalStringArg(data, ctx, arena) + '\n';

  const LhsIndexPin kPin(expr->args[0], ctx, arena);
  const std::optional<MemorySelection> kSelection =
      SelectMemory(kTask, MemoryRequestOf(*expr, 0));
  if (kSelection.has_value()) LoadMemory(kTask, *kSelection, text);
  return MakeLogic4VecVal(arena, 1, 0);
}

}  // namespace delta
