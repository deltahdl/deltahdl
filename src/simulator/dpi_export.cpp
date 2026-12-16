#include "simulator/dpi_export.h"

#include <cstddef>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/design_scopes.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_formal_type.h"
#include "simulator/dpi_runtime.h"
#include "simulator/dpi_task_call.h"
#include "simulator/eval_function_internal.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"

namespace delta {

std::string DpiInstanceScopeName(std::string_view prefix,
                                 const SimContext& ctx) {
  std::string_view path = prefix;
  if (!path.empty() && path.back() == '.') path.remove_suffix(1);
  const std::string_view kTop = ctx.FirstTopModule();
  if (path.empty()) return std::string(kTop);
  if (kTop.empty() || ctx.IsParallelTop(path.substr(0, path.find('.')))) {
    return std::string(path);
  }
  return std::string(kTop) + "." + std::string(path);
}

namespace {

DpiRtArgCallback ExportImplementation(DpiRuntime& dpi, SimContext& ctx,
                                      size_t index, std::string_view key,
                                      bool is_task) {
  DpiRuntime* runtime = &dpi;
  if (is_task) {
    return [runtime, index, key](std::vector<DpiArgValue>& args) {
      return RunExportedTaskFromC(runtime->Exports()[index], key, args);
    };
  }
  SimContext* run = &ctx;
  return [runtime, run, index, key](std::vector<DpiArgValue>& args) {
    return CallDpiExportedFunction(key, runtime->Exports()[index], args, *run);
  };
}

struct ExportScope {
  std::string owner;
  std::string name;
  const ScopeMap& parameters;
};

void RegisterDpiExport(const ModuleItem* item, const ExportScope& scope,
                       SimContext& ctx) {
  const std::string& key = *ctx.GetArena().Create<std::string>(
      scope.owner + std::string(item->name));
  const ModuleItem* subroutine = ctx.FindFunction(key);
  DpiRuntime& dpi = ctx.AcquireDpiRuntime();
  DpiRtExport exp;
  exp.sv_name = item->name;
  exp.c_name = item->dpi_c_name.empty() ? item->name : item->dpi_c_name;
  exp.scope_name = scope.name;
  exp.is_task = item->dpi_is_task;
  DpiRegisterScope(exp.scope_name);
  if (subroutine != nullptr) {
    exp.return_type =
        exp.is_task ? DataTypeKind::kVoid : subroutine->return_type.kind;
    for (const FunctionArg& arg : subroutine->func_args) {
      exp.args.push_back(DpiFormalOfArg(arg, scope.parameters));
    }
    exp.arg_impl =
        ExportImplementation(dpi, ctx, dpi.Exports().size(), key, exp.is_task);
  }
  dpi.RegisterExport(std::move(exp));
}

}  // namespace

void RegisterModuleDpiExports(const RtlirModule* mod, std::string_view prefix,
                              SimContext& ctx) {
  if (mod->dpi_export_decls.empty()) return;
  const ScopeMap kParameters = DpiParameterScope(*mod);
  const std::string kOwner =
      prefix.empty() ? std::string(mod->name) + "." : std::string(prefix);
  const std::string kInstance = DpiInstanceScopeName(prefix, ctx);
  std::unordered_set<const ModuleItem*> in_blocks;
  for (const RtlirGenBlockSubroutine& exp : mod->gen_block_dpi_exports) {
    in_blocks.insert(exp.decl);
    RegisterDpiExport(
        exp.decl,
        {kOwner + GenBlockKey(exp.gen_block_path) + ".",
         GenerateBlockPath(kInstance, exp.gen_block_path), kParameters},
        ctx);
  }
  for (const ModuleItem* item : mod->dpi_export_decls) {
    if (!in_blocks.contains(item))
      RegisterDpiExport(item, {kOwner, kInstance, kParameters}, ctx);
  }
}

void RegisterScopeDpiExports(const std::vector<ModuleItem*>& items,
                             std::string_view scope, SimContext& ctx) {
  const ScopeMap kNoParameters;
  const std::string kOwner = std::string(scope) + "::";
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kDpiExport)
      RegisterDpiExport(item, {kOwner, kOwner, kNoParameters}, ctx);
  }
}

}  // namespace delta
