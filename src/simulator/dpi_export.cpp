#include "simulator/dpi_export.h"

#include <algorithm>
#include <cstddef>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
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

std::string ExportedSubroutineKey(const RtlirModule& mod,
                                  std::string_view prefix,
                                  std::string_view name) {
  auto sub = std::ranges::find_if(mod.gen_block_subroutines,
                                  [&](const RtlirGenBlockSubroutine& entry) {
                                    return entry.decl->name == name;
                                  });
  const std::string kBlock = sub == mod.gen_block_subroutines.end()
                                 ? std::string()
                                 : GenBlockKey(sub->gen_block_path) + ".";
  return std::string(prefix) + kBlock + std::string(name);
}

}  // namespace

void RegisterModuleDpiExports(const RtlirModule* mod, std::string_view prefix,
                              SimContext& ctx) {
  const ScopeMap kScope = DpiParameterScope(*mod);
  for (const ModuleItem* item : mod->dpi_export_decls) {
    const std::string kKey = ExportedSubroutineKey(*mod, prefix, item->name);
    const ModuleItem* subroutine = ctx.FindFunction(kKey);
    DpiRuntime& dpi = ctx.AcquireDpiRuntime();
    DpiRtExport exp;
    exp.sv_name = item->name;
    exp.c_name = item->dpi_c_name.empty() ? item->name : item->dpi_c_name;
    exp.scope_name = DpiInstanceScopeName(prefix, ctx);
    exp.is_task = item->dpi_is_task;
    DpiRegisterScope(exp.scope_name);
    if (subroutine != nullptr) {
      exp.return_type =
          exp.is_task ? DataTypeKind::kVoid : subroutine->return_type.kind;
      for (const FunctionArg& arg : subroutine->func_args) {
        exp.args.push_back(DpiFormalOfArg(arg, kScope));
      }
      exp.arg_impl = ExportImplementation(
          dpi, ctx, dpi.Exports().size(),
          *ctx.GetArena().Create<std::string>(kKey), exp.is_task);
    }
    dpi.RegisterExport(std::move(exp));
  }
}

}  // namespace delta
