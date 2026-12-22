#include <algorithm>
#include <string>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/plusarg_user_string.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"

namespace delta {

static const std::string* FirstPlusargStartingWith(const std::string& prefix,
                                                   const SimContext& ctx) {
  const std::vector<std::string>& plusargs = ctx.GetPlusArgs();
  const auto kFound =
      std::ranges::find_if(plusargs, [&prefix](const std::string& plusarg) {
        return plusarg.starts_with(prefix);
      });
  return kFound == plusargs.end() ? nullptr : &*kFound;
}

Logic4Vec EvalTestPlusargs(const Expr* expr, SimContext& ctx, Arena& arena) {
  const std::string kPrefix =
      FormatValueAsString(EvalExpr(expr->args[0], ctx, arena));
  const std::string* found = FirstPlusargStartingWith(kPrefix, ctx);
  return MakeLogic4VecVal(arena, 32, found == nullptr ? 0 : 1);
}

Logic4Vec EvalValuePlusargs(const Expr* expr, SimContext& ctx, Arena& arena) {
  const Expr* user_string = expr->args[0];
  const PlusargUserString kUser = ReadPlusargUserString(
      FormatValueAsString(EvalExpr(user_string, ctx, arena)));
  if (!kUser.fault.empty()) {
    ctx.GetDiag().Error(user_string->range.start, kUser.fault,
                        Subclause("21.6"));
    return MakeLogic4VecVal(arena, 32, 0);
  }
  const std::string* found = FirstPlusargStartingWith(kUser.plusarg, ctx);
  if (found == nullptr) return MakeLogic4VecVal(arena, 32, 0);
  StoreConvertedText(kUser.conversion, found->substr(kUser.plusarg.size()),
                     expr->args[1], ctx, arena);
  return MakeLogic4VecVal(arena, 32, 1);
}

}  // namespace delta
