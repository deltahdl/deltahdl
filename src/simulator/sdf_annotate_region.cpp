#include "simulator/sdf_annotate_region.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "parser/ast_expr.h"
#include "simulator/evaluation.h"
#include "simulator/scope_hier_name.h"
#include "simulator/sdf_parser.h"
#include "simulator/sim_context.h"

namespace delta {

namespace {

std::string ScopeText(const Expr* e, SimContext& ctx, Arena& arena) {
  switch (e->kind) {
    case ExprKind::kIdentifier: {
      if (e->scope_prefix.empty()) return std::string(e->text);
      const std::string kScope(e->scope_prefix);
      return kScope + (kScope == "$root" ? "." : "::") + std::string(e->text);
    }
    case ExprKind::kMemberAccess:
      return ScopeText(e->lhs, ctx, arena) + "." + std::string(e->rhs->text);
    case ExprKind::kSelect: {
      if (e->index_end != nullptr) return {};
      const auto kIndex =
          static_cast<int32_t>(EvalExpr(e->index, ctx, arena).ToUint64());
      return ScopeText(e->base, ctx, arena) + "[" + std::to_string(kIndex) +
             "]";
    }
    default:
      return {};
  }
}

std::optional<std::string> InstanceKeyOf(std::string_view path,
                                         const SimContext& ctx) {
  const std::string_view kTop = ctx.FirstTopModule();
  if (path == kTop) return std::string();
  const std::string_view kHead = path.substr(0, path.find('.'));
  if (kHead == kTop) {
    path.remove_prefix(kTop.size() + 1);
  } else if (!ctx.IsParallelTop(kHead)) {
    return std::nullopt;
  }
  const std::string_view kKey = ctx.FindInstanceKeyOfPath(path);
  if (!kKey.empty()) return std::string(kKey);
  std::string own(path);
  if (ctx.FindInstanceType(own).empty() ||
      !ctx.FindInstancePath(own + ".").empty()) {
    return std::nullopt;
  }
  return own;
}

std::optional<std::string> InstanceAt(std::string path, const SimContext& ctx) {
  if (!InstanceKeyOf(path, ctx).has_value()) return std::nullopt;
  return path;
}

std::optional<std::string> InstanceUnder(const std::string& scope,
                                         const std::string& name,
                                         const SimContext& ctx) {
  return InstanceAt(scope + "." + name, ctx);
}

std::optional<std::string> InstanceThroughModuleName(const std::string& scope,
                                                     const std::string& name,
                                                     const SimContext& ctx) {
  const std::optional<std::string> kKey = InstanceKeyOf(scope, ctx);
  if (!kKey.has_value()) return std::nullopt;
  const std::string_view kModule = ctx.FindInstanceType(*kKey);
  if (name.substr(0, name.find('.')) != kModule) return std::nullopt;
  return InstanceAt(scope + name.substr(kModule.size()), ctx);
}

std::optional<std::string> InstanceNamed(const std::string& name,
                                         const SimContext& ctx) {
  constexpr std::string_view kRoot = "$root.";
  if (name.starts_with(kRoot)) {
    return InstanceAt(name.substr(kRoot.size()), ctx);
  }
  const std::string kFirst = name.substr(0, name.find('.'));
  const std::size_t kOwnModule =
      InstanceHierName(ctx.ActiveInstancePrefix(), ctx).size();
  std::string scope = ScopeHierName(ctx);
  while (!scope.empty()) {
    std::optional<std::string> below = InstanceUnder(scope, name, ctx);
    if (!below.has_value()) below = InstanceThroughModuleName(scope, name, ctx);
    if (below.has_value()) return below;
    if (scope.size() >= kOwnModule && InstanceUnder(scope, kFirst, ctx)) {
      return std::nullopt;
    }
    const std::size_t kDot = scope.rfind('.');
    scope.resize(kDot == std::string::npos ? 0 : kDot);
  }
  return InstanceAt(name, ctx);
}

std::string SdfCellPath(const SdfCell& cell, const std::string& region,
                        const SimContext& ctx) {
  std::string path = cell.instance;
  if (path.empty()) return region;
  std::ranges::replace(path, '/', '.');
  const std::string kHead = path.substr(0, path.find('.'));
  if (kHead == ctx.FirstTopModule() || ctx.IsParallelTop(kHead)) return path;
  return region + "." + path;
}

std::string InstancePrefixOf(const std::string& path, const SimContext& ctx) {
  std::string prefix = InstanceKeyOf(path, ctx).value_or(path);
  if (!prefix.empty()) prefix += '.';
  return prefix;
}

}  // namespace

std::optional<std::string> SdfAnnotateRegion(const Expr& call, SimContext& ctx,
                                             Arena& arena) {
  if (call.args.size() < 2 || call.args[1] == nullptr) {
    return InstanceHierName(ctx.ActiveInstancePrefix(), ctx);
  }
  const std::string kName = ScopeText(call.args[1], ctx, arena);
  if (kName.empty() || ctx.FindVariable(kName) != nullptr) {
    return std::nullopt;
  }
  return InstanceNamed(kName, ctx);
}

void PlaceSdfCells(SdfFile& file, const std::string& region,
                   const SimContext& ctx) {
  const std::string kBelow = region + ".";
  std::vector<SdfCell> placed;
  placed.reserve(file.cells.size());
  for (SdfCell& cell : file.cells) {
    const std::string kPath = SdfCellPath(cell, region, ctx);
    if (kPath != region && !kPath.starts_with(kBelow)) continue;
    cell.inst_prefix = InstancePrefixOf(kPath, ctx);
    placed.push_back(std::move(cell));
  }
  file.cells = std::move(placed);
}

}  // namespace delta
