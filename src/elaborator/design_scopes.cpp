#include "elaborator/design_scopes.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/design_scope_record.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"

namespace delta {

namespace {

using LocKey = std::tuple<uint32_t, uint32_t, uint32_t>;

LocKey KeyOf(SourceLoc loc) { return {loc.file_id, loc.line, loc.column}; }

void AppendLevel(std::string& path, std::string_view level) {
  path += '.';
  path += level;
}

void CollectBlockScopes(const Stmt* s, const std::string& path,
                        bool label_is_statement_label,
                        std::vector<DesignScope>& out) {
  if (s == nullptr) return;
  std::string here = path;
  if (label_is_statement_label && !s->label.empty()) {
    AppendLevel(here, s->label);
    out.push_back({here, DesignScopeKind::kNamedBlock, {}, s->range, {}});
  }
  ForEachChildStmt(
      s, [&](const Stmt* sub) { CollectBlockScopes(sub, here, true, out); });
}

void CollectRoutineScopes(const ModuleItem* routine, std::string path,
                          std::vector<DesignScope>& out) {
  AppendLevel(path, routine->name);
  const DesignScopeKind kKind = routine->kind == ModuleItemKind::kTaskDecl
                                    ? DesignScopeKind::kTask
                                    : DesignScopeKind::kFunction;
  out.push_back({path, kKind, {}, {routine->loc, routine->end}, {}});
  for (const Stmt* s : routine->func_body_stmts) {
    CollectBlockScopes(s, path, true, out);
  }
}

std::string ChildInstancePath(const std::string& path,
                              const RtlirModuleInst& child) {
  std::string out = GenerateBlockPath(path, child.gen_block_path);
  AppendLevel(out, child.simple_inst_name);
  for (int64_t index : child.array.indices) out += std::format("[{}]", index);
  return out;
}

void CollectSubroutineScopes(const RtlirModule* mod, const std::string& path,
                             std::vector<DesignScope>& out) {
  std::set<LocKey> generated;
  for (const RtlirGenBlockSubroutine& sub : mod->gen_block_subroutines) {
    generated.insert(KeyOf(sub.decl->loc));
    CollectRoutineScopes(sub.decl, GenerateBlockPath(path, sub.gen_block_path),
                         out);
  }
  for (const ModuleItem* routine : mod->function_decls) {
    if (routine->method_class.empty() &&
        generated.count(KeyOf(routine->loc)) == 0) {
      CollectRoutineScopes(routine, path, out);
    }
  }
}

void CollectModuleScopes(const RtlirModule* mod, const std::string& path,
                         std::vector<DesignScope>& out) {
  const std::size_t kFirst = out.size();
  out.push_back({path, DefinitionKind(*mod), mod->name, mod->decl->range, {}});
  for (const HierPath& block : mod->gen_block_instances) {
    out.push_back({GenerateBlockPath(path, block),
                   DesignScopeKind::kGenerateBlock,
                   {},
                   {},
                   {}});
  }
  CollectSubroutineScopes(mod, path, out);
  for (const auto& proc : mod->processes) {
    const bool kWrittenProcedure =
        !proc.is_static_assertion && !proc.is_concurrent_clocked;
    CollectBlockScopes(proc.body, GenerateBlockPath(path, proc.gen_block_path),
                       kWrittenProcedure, out);
  }
  for (std::size_t i = kFirst; i < out.size(); ++i)
    out[i].timescale = mod->timescale;
  for (const auto& child : mod->children) {
    if (child.resolved == nullptr) continue;
    CollectModuleScopes(child.resolved, ChildInstancePath(path, child), out);
  }
}

void CollectInstanceVariables(const RtlirModule* mod, const std::string& path,
                              const std::string& prefix,
                              std::vector<ScopeDeclaredVariables>& out) {
  ScopeDeclaredVariables here{path, prefix, {}};
  for (const auto& net : mod->nets) here.names.emplace_back(net.name);
  for (const auto& var : mod->variables) here.names.emplace_back(var.name);
  out.push_back(std::move(here));
  for (const auto& child : mod->children) {
    std::string inst(child.inst_name);
    std::string child_path = path;
    child_path += '.';
    child_path += inst;
    std::string child_prefix = prefix;
    child_prefix += inst;
    child_prefix += '.';
    CollectInstanceVariables(child.resolved, child_path, child_prefix, out);
  }
}

}  // namespace

std::string GenerateBlockPath(std::string path, const HierPath& steps) {
  for (const HierStep& step : steps) {
    AppendLevel(path, step.name.empty() ? step.external_name : step.name);
    if (step.has_index) path += std::format("[{}]", step.index);
  }
  return path;
}

DesignScopeKind DefinitionKind(const RtlirModule& mod) {
  if (mod.is_interface) return DesignScopeKind::kInterface;
  if (mod.is_program) return DesignScopeKind::kProgram;
  if (mod.is_checker) return DesignScopeKind::kChecker;
  return DesignScopeKind::kModule;
}

bool HoldsATopLevelModule(const RtlirDesign& design) {
  return std::ranges::any_of(design.top_modules, [](const RtlirModule* top) {
    return DefinitionKind(*top) == DesignScopeKind::kModule;
  });
}

bool IsModuleTaskFunctionOrNamedBlock(DesignScopeKind kind) {
  return kind == DesignScopeKind::kModule || kind == DesignScopeKind::kTask ||
         kind == DesignScopeKind::kFunction ||
         kind == DesignScopeKind::kNamedBlock;
}

std::vector<DesignScope> DesignScopes(const RtlirDesign* design) {
  std::vector<DesignScope> out;
  for (const auto* top : design->top_modules) {
    CollectModuleScopes(top, std::string(top->name), out);
  }
  return out;
}

std::vector<ScopeDeclaredVariables> ModuleInstanceVariables(
    const RtlirDesign* design) {
  std::vector<ScopeDeclaredVariables> out;
  for (const auto* top : design->top_modules) {
    CollectInstanceVariables(top, std::string(top->name), "", out);
  }
  return out;
}

}  // namespace delta
