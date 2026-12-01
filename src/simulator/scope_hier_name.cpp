#include "simulator/scope_hier_name.h"

#include <cstddef>
#include <string>
#include <string_view>
#include <vector>

#include "simulator/process.h"
#include "simulator/sim_context.h"

namespace delta {

namespace {

void AppendLevel(std::string& name, std::string_view part) {
  if (part.empty()) return;
  if (!name.empty()) name += '.';
  name += std::string(part);
}

void AppendInstanceLevels(std::string& name, std::string_view inst_prefix,
                          const SimContext& ctx) {
  std::string prefix(ctx.FindInstancePath(inst_prefix));
  if (prefix.empty()) {
    prefix = inst_prefix;
    if (!prefix.empty() && prefix.back() == '.') prefix.pop_back();
  }
  AppendLevel(name, prefix);
}

std::string TopLevelName(std::string_view prefix, const SimContext& ctx) {
  bool parallel = ctx.IsParallelTop(prefix.substr(0, prefix.find('.')));
  return std::string(parallel ? "" : ctx.FindInstanceType(""));
}

std::string InstanceHierName(std::string_view inst_prefix,
                             const SimContext& ctx) {
  std::string name = TopLevelName(inst_prefix, ctx);
  AppendInstanceLevels(name, inst_prefix, ctx);
  return name;
}

std::string LoweringHierName(const SimContext& ctx) {
  std::string name = InstanceHierName(ctx.ActiveInstancePrefix(), ctx);
  AppendLevel(name, ctx.LoweringGenBlockName());
  return name;
}

std::string CurrentProcessHierName(const Process& proc, const SimContext& ctx) {
  if (proc.caller_inst_prefixes.empty()) return ProcessHierName(proc, ctx);
  std::string name = InstanceHierName(ctx.ActiveInstancePrefix(), ctx);
  AppendLevel(name, proc.gen_block_name);
  return name;
}

}  // namespace

std::string ProcessHierName(const Process& proc, const SimContext& ctx) {
  std::string name = InstanceHierName(proc.inst_prefix, ctx);
  AppendLevel(name, proc.gen_block_name);
  return name;
}

std::string ScopeHierName(const SimContext& ctx) {
  Process* proc = ctx.CurrentProcess();
  std::string name = proc != nullptr ? CurrentProcessHierName(*proc, ctx)
                                     : LoweringHierName(ctx);
  const std::vector<std::string_view>& scopes = ctx.ActiveNamedScopes();
  for (size_t i = ctx.SubroutineNamedScopeBase(); i < scopes.size(); ++i) {
    AppendLevel(name, scopes[i]);
  }
  return name;
}

}  // namespace delta
