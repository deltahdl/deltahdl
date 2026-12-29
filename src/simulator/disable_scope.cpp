#include "simulator/disable_scope.h"

#include <algorithm>
#include <cstddef>
#include <functional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "simulator/eval_function_hier.h"
#include "simulator/lowerer.h"
#include "simulator/process.h"
#include "simulator/sim_context.h"
#include "simulator/virtual_interface.h"

namespace delta {

std::string StandingPlace(const Process& proc) {
  std::string place = proc.inst_prefix;
  place += SimContext::GenBlockPrefixOf(proc);
  return place;
}

namespace {

struct StandingScopes {
  std::string base;
  std::vector<std::string_view> labels;
  std::vector<std::string> keys;
};

StandingScopes ScopesOf(const Process& proc, SimContext& ctx) {
  StandingScopes scopes;
  scopes.base = StandingPlace(proc);
  scopes.labels = proc.spawned_in_named_scopes;
  const std::vector<std::string_view>& own = &proc == ctx.CurrentProcess()
                                                 ? ctx.ActiveNamedScopes()
                                                 : proc.saved_named_scopes;
  scopes.labels.insert(scopes.labels.end(), own.begin(), own.end());
  std::string path;
  for (std::string_view label : scopes.labels) {
    if (ctx.FindFunction(label) != nullptr) path.clear();
    if (!path.empty()) path += '.';
    path += label;
    scopes.keys.push_back(scopes.base + path);
  }
  return scopes;
}

bool StandsIn(const StandingScopes& scopes, std::string_view key) {
  if (std::ranges::find(scopes.keys, key) != scopes.keys.end()) return true;
  const std::size_t kDot = key.rfind('.');
  const std::string_view kLeaf = key.substr(kDot + 1);
  if (std::ranges::find(scopes.labels, kLeaf) != scopes.labels.end()) {
    return false;
  }
  std::string_view inner = scopes.base;
  if (!scopes.keys.empty()) {
    inner = scopes.keys.back();
  } else if (inner.ends_with('.')) {
    inner.remove_suffix(1);
  }
  return key.substr(0, kDot == std::string_view::npos ? 0 : kDot) == inner;
}

std::string GenBlockPrefix(const HierPath& path) {
  std::string prefix;
  for (const HierStep& step : path) {
    prefix += step.external_name;
    prefix += '_';
    if (!step.has_index) continue;
    prefix += std::to_string(step.index);
    prefix += '_';
  }
  return prefix;
}

std::string GenBlockLevel(std::string level) {
  std::ranges::replace(level, '[', '_');
  std::erase(level, ']');
  level += '_';
  return level;
}

std::string KeyUnder(std::string scope, std::string_view path,
                     const SimContext& ctx) {
  for (std::size_t dot = path.find('.'); dot != std::string_view::npos;
       dot = path.find('.')) {
    const std::string kLevel(path.substr(0, dot));
    path.remove_prefix(dot + 1);
    std::string block = scope + GenBlockLevel(kLevel);
    if (ctx.DeclaresGenBlock(block)) {
      scope = std::move(block);
      continue;
    }
    const std::string_view kPort =
        ctx.FindInterfacePortInstance(scope + kLevel);
    scope = kPort.empty() ? scope + kLevel : std::string(kPort);
    scope += '.';
  }
  scope += path;
  return scope;
}

void AddUpwardKeys(const std::string& path, std::string inst,
                   const SimContext& ctx, std::vector<std::string>& keys) {
  const std::size_t kDot = path.find('.');
  const std::string kModule = path.substr(0, kDot);
  for (;;) {
    keys.push_back(KeyUnder(inst, path, ctx));
    const std::string_view kName =
        std::string_view(inst).substr(0, inst.rfind('.'));
    if (kDot != std::string::npos && ctx.FindInstanceType(kName) == kModule) {
      keys.push_back(KeyUnder(inst, path.substr(kDot + 1), ctx));
    }
    if (inst.empty()) return;
    const std::vector<std::string> kBlocks = ctx.InstanceGenBlocks(inst);
    inst = ctx.InstantiatingPrefix(inst);
    for (std::size_t i = kBlocks.size(); i > 0; --i) {
      keys.push_back(KeyUnder(inst + kBlocks[i - 1], path, ctx));
    }
  }
}

std::vector<std::string> CandidateKeys(const std::string& path,
                                       const Process& self, SimContext& ctx) {
  std::vector<std::string> keys;
  const StandingScopes kMine = ScopesOf(self, ctx);
  const std::size_t kOwn = ctx.SubroutineNamedScopeBase();
  for (std::size_t i = kMine.labels.size(); i > kOwn; --i) {
    keys.push_back(kMine.keys[i - 1] + "." + path);
    if (ctx.FindFunction(kMine.labels[i - 1]) != nullptr) break;
  }
  for (std::size_t i = SimContext::GenBlockDepthOf(self); i > 0; --i) {
    keys.push_back(
        KeyUnder(self.inst_prefix + self.gen_prefixes[i - 1], path, ctx));
  }
  AddUpwardKeys(path, self.inst_prefix, ctx, keys);
  return keys;
}

std::string KeyThroughVirtualInterface(const Expr& name, SimContext& ctx) {
  if (name.kind != ExprKind::kMemberAccess) return {};
  const VirtualInterfaceBase kBase =
      ResolveVirtualInterfaceBaseExpr(name.lhs, ctx, ctx.GetArena());
  if (!kBase.is_virtual_interface) return {};
  std::string key(ctx.VirtualInterfaceScope(kBase.handle));
  key += '.';
  key += EvaluatedHierarchicalPath(name.rhs, ctx, ctx.GetArena());
  return key;
}

std::vector<std::string> KeysNamedBy(const Expr& name, const Process& self,
                                     SimContext& ctx) {
  std::string through_interface = KeyThroughVirtualInterface(name, ctx);
  if (!through_interface.empty()) return {std::move(through_interface)};
  return CandidateKeys(EvaluatedHierarchicalPath(&name, ctx, ctx.GetArena()),
                       self, ctx);
}

void NoteLabelledStmts(const Stmt* s, const std::string& scope,
                       const std::function<void(const std::string&)>& note) {
  if (s == nullptr) return;
  std::string inner = scope;
  if (!s->label.empty()) {
    inner += s->label;
    note(inner);
    inner += '.';
  }
  ForEachChildStmt(s, [&inner, &note](const Stmt* sub) {
    NoteLabelledStmts(sub, inner, note);
  });
}

void DeclareLabelledStmts(const Stmt* s, const std::string& scope,
                          SimContext& ctx) {
  NoteLabelledStmts(
      s, scope, [&ctx](const std::string& key) { ctx.DeclareNamedScope(key); });
}

void DeclareSubroutine(const ModuleItem* func, std::string base,
                       SimContext& ctx) {
  base += func->name;
  ctx.DeclareNamedScope(base);
  base += '.';
  for (const Stmt* s : func->func_body_stmts) {
    DeclareLabelledStmts(s, base, ctx);
  }
}

std::string InnermostGenBlock(const GenBlockPrefixes& prefixes) {
  return prefixes.empty() ? std::string() : std::string(prefixes.back());
}

}  // namespace

DisabledScope FindDisabledScope(const Expr* name,
                                const std::vector<Process*>& procs,
                                SimContext& ctx) {
  const Process* self = ctx.CurrentProcess();
  if (self == nullptr) return {.key = {}, .running = procs};
  std::vector<StandingScopes> standing;
  standing.reserve(procs.size());
  for (const Process* proc : procs) standing.push_back(ScopesOf(*proc, ctx));
  for (const std::string& key : KeysNamedBy(*name, *self, ctx)) {
    std::vector<Process*> in;
    for (std::size_t i = 0; i < procs.size(); ++i) {
      if (StandsIn(standing[i], key)) in.push_back(procs[i]);
    }
    if (!in.empty() || ctx.DeclaresNamedScope(key)) {
      return {.key = key, .running = in};
    }
  }
  return {};
}

bool RunningFunctionDeclares(const Expr* name, SimContext& ctx) {
  std::unordered_set<std::string> declared;
  for (const Stmt* s :
       ctx.NamingSubroutineFrame()->subroutine->func_body_stmts) {
    NoteLabelledStmts(
        s, {}, [&declared](const std::string& key) { declared.insert(key); });
  }
  const std::string kPath =
      EvaluatedHierarchicalPath(name, ctx, ctx.GetArena());
  std::string around;
  if (declared.contains(kPath)) return true;
  return std::ranges::any_of(ctx.NamedScopePath(),
                             [&around, &declared, &kPath](std::string_view in) {
                               around += in;
                               around += '.';
                               return declared.contains(around + kPath);
                             });
}

void DeclareModuleNamedScopes(const RtlirModule& mod,
                              std::string_view inst_prefix, SimContext& ctx) {
  const std::string kInstance(inst_prefix);
  for (const HierPath& block : mod.gen_block_instances) {
    ctx.DeclareGenBlock(kInstance + GenBlockPrefix(block));
  }
  for (const RtlirProcess& proc : mod.processes) {
    DeclareLabelledStmts(
        proc.body, kInstance + InnermostGenBlock(proc.gen_block_prefixes), ctx);
  }
  for (const RtlirGenBlockSubroutine& sub : mod.gen_block_subroutines) {
    DeclareSubroutine(
        sub.decl, kInstance + InnermostGenBlock(sub.gen_block_prefixes), ctx);
  }
  for (const ModuleItem* func : mod.function_decls) {
    if (func->method_class.empty() && DeclaringGenBlock(func, &mod) == nullptr)
      DeclareSubroutine(func, kInstance, ctx);
  }
}

}  // namespace delta
