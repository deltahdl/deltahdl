#include "simulator/scope_hier_name.h"

#include <string>
#include <string_view>

#include "parser/ast_class.h"
#include "parser/ast_module.h"
#include "simulator/class_object.h"
#include "simulator/process.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/unit_scopes.h"

namespace delta {

namespace {

void AppendLevel(std::string& name, std::string_view part) {
  if (part.empty()) return;
  if (!name.empty() && !name.ends_with("::")) name += '.';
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

}  // namespace

std::string InstanceHierName(std::string_view inst_prefix,
                             const SimContext& ctx) {
  std::string name = TopLevelName(inst_prefix, ctx);
  AppendInstanceLevels(name, inst_prefix, ctx);
  return name;
}

namespace {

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

std::string OwnerScopeName(std::string_view owner) {
  if (UnitScopes::IsUnitScope(owner)) return "$unit::";
  return std::string(owner) + "::";
}

std::string CallerHierName(const SimContext& ctx) {
  Process* proc = ctx.CurrentProcess();
  return proc != nullptr ? CurrentProcessHierName(*proc, ctx)
                         : LoweringHierName(ctx);
}

std::string ClassHierName(const ClassTypeInfo& cls, const SimContext& ctx);

std::string ClassScopeName(const ClassTypeInfo& cls, const SimContext& ctx) {
  if (cls.enclosing != nullptr)
    return ClassHierName(*cls.enclosing, ctx) + "::";
  if (!cls.package.empty()) return OwnerScopeName(cls.package);
  if (cls.in_generate_block) return CallerHierName(ctx);
  return InstanceHierName(ctx.ActiveInstancePrefix(), ctx);
}

std::string ClassHierName(const ClassTypeInfo& cls, const SimContext& ctx) {
  std::string name = ClassScopeName(cls, ctx);
  AppendLevel(name, cls.decl->name);
  return name;
}

std::string SubroutineOwnerName(const SimContext& ctx) {
  const Scope* frame = ctx.NamingSubroutineFrame();
  if (frame == nullptr) return {};
  const ModuleItem* sub = frame->subroutine;
  if (const ClassTypeInfo* cls = ctx.MethodClass(sub)) {
    return ClassHierName(*cls, ctx) + "::" + std::string(sub->name);
  }
  std::string_view owner = ctx.StaticFrameOwner(sub);
  return owner.empty() ? std::string() : OwnerScopeName(owner);
}

}  // namespace

std::string ProcessHierName(const Process& proc, const SimContext& ctx) {
  std::string name = InstanceHierName(proc.inst_prefix, ctx);
  AppendLevel(name, proc.gen_block_name);
  return name;
}

std::string ScopeHierName(const SimContext& ctx) {
  std::string name = SubroutineOwnerName(ctx);
  if (name.empty()) name = CallerHierName(ctx);
  for (std::string_view scope : ctx.NamedScopePath()) AppendLevel(name, scope);
  return name;
}

static std::string BindingPrefix(const SimContext& ctx) {
  const Process* proc = ctx.CurrentProcess();
  if (proc != nullptr && !proc->caller_inst_prefixes.empty())
    return proc->inst_prefix;
  return ctx.DeferredBindingScope().value_or(ctx.ActiveInstancePrefix());
}

std::string LibraryBinding(const SimContext& ctx) {
  std::string prefix = BindingPrefix(ctx);
  if (!prefix.empty()) prefix.pop_back();
  const std::string_view kBinding = ctx.FindInstanceBinding(prefix);
  return kBinding.empty() ? "<library.cell>" : std::string(kBinding);
}

}  // namespace delta
