#include "simulator/eval_annex_d_scopes.h"

#include <cstddef>
#include <cstdint>
#include <format>
#include <ostream>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "common/types.h"
#include "elaborator/design_scope_record.h"
#include "parser/ast_expr.h"
#include "simulator/evaluation.h"
#include "simulator/scope_hier_name.h"
#include "simulator/sim_context.h"

namespace delta {

namespace {

void AppendScopeArgument(const Expr* e, SimContext& ctx, Arena& arena,
                         ScopeArgument& out) {
  switch (e->kind) {
    case ExprKind::kMemberAccess:
      AppendScopeArgument(e->lhs, ctx, arena, out);
      out.name += '.';
      out.name += e->rhs->text;
      return;
    case ExprKind::kSelect:
      AppendScopeArgument(e->base, ctx, arena, out);
      out.name += std::format(
          "[{}]",
          static_cast<int64_t>(EvalExpr(e->index, ctx, arena).ToUint64()));
      return;
    default:
      out.from_root = e->scope_prefix == "$root";
      if (!e->scope_prefix.empty() && !out.from_root) {
        out.name += e->scope_prefix;
        out.name += '.';
      }
      out.name += e->text;
  }
}

std::string ParentLevel(const std::string& level) {
  const size_t kDot = level.rfind('.');
  return kDot == std::string::npos ? std::string() : level.substr(0, kDot);
}

const DesignScope* ScopeReachedFrom(const std::string& name,
                                    const SimContext& ctx) {
  const std::string_view kName(name);
  const std::string_view kFirst = kName.substr(0, kName.find_first_of(".["));
  const std::string_view kRest = kName.substr(kFirst.size());
  for (std::string level = ScopeHierName(ctx); !level.empty();
       level = ParentLevel(level)) {
    std::string below = level;
    below += '.';
    below += name;
    if (const DesignScope* found = ctx.FindDesignScope(below)) return found;
    const DesignScope* here = ctx.FindDesignScope(level);
    if (here == nullptr || here->definition != kFirst) continue;
    if (const DesignScope* found =
            ctx.FindDesignScope(level + std::string(kRest))) {
      return found;
    }
  }
  return ctx.FindDesignScope(name);
}

std::string_view ListedKindName(DesignScopeKind kind) {
  switch (kind) {
    case DesignScopeKind::kTask:
      return "task";
    case DesignScopeKind::kFunction:
      return "function";
    case DesignScopeKind::kNamedBlock:
      return "named block";
    default:
      return "module";
  }
}

void WriteListing(const DesignScope& scope, SimContext& ctx) {
  std::ostream& out = ctx.Out();
  out << ListedKindName(scope.kind) << ' ' << scope.name << '\n';
  const SourceManager& sources = ctx.GetDiag().Sources();
  for (uint32_t line = scope.source.start.line; line <= scope.source.end.line;
       ++line) {
    const SourceLoc kAt{scope.source.start.file_id, line, 1};
    if (!sources.IsProtected(kAt)) out << sources.GetLineText(kAt) << '\n';
  }
}

bool ListedIfListable(const DesignScope* scope, SimContext& ctx) {
  if (scope == nullptr || !IsModuleTaskFunctionOrNamedBlock(scope->kind)) {
    return false;
  }
  WriteListing(*scope, ctx);
  return true;
}

}  // namespace

ScopeArgument ScopeArgumentOf(const Expr* e, SimContext& ctx, Arena& arena) {
  ScopeArgument out;
  AppendScopeArgument(e, ctx, arena, out);
  return out;
}

Logic4Vec EvalAnnexDList(const Expr* expr, SimContext& ctx, Arena& arena) {
  if (expr->args.empty()) {
    ListedIfListable(ctx.FindDesignScope(ctx.InteractiveScope()), ctx);
    return MakeLogic4VecVal(arena, 1, 0);
  }
  const ScopeArgument kArg = ScopeArgumentOf(expr->args[0], ctx, arena);
  const DesignScope* scope = kArg.from_root ? ctx.FindDesignScope(kArg.name)
                                            : ScopeReachedFrom(kArg.name, ctx);
  if (!ListedIfListable(scope, ctx)) {
    ctx.GetDiag().Error(expr->args[0]->range.start,
                        "$list takes the name of a module, task, function, or "
                        "named block, and '" +
                            kArg.name + "' is none",
                        Subclause("D.6"));
  }
  return MakeLogic4VecVal(arena, 1, 0);
}

}  // namespace delta
