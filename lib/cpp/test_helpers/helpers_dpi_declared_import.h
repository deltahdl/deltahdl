#pragma once

#include <string_view>
#include <utility>

#include "parser/ast_module.h"
#include "simulator/dpi_runtime.h"
#include "simulator/sim_context.h"

using namespace delta;

inline void DeclareImport(SimContext& ctx, DpiRtFunction func) {
  auto* decl = ctx.GetArena().Create<ModuleItem>();
  decl->kind = ModuleItemKind::kDpiImport;
  decl->name = func.sv_name;
  decl->return_type.kind = func.return_type;
  decl->dpi_is_task = func.is_task;
  ctx.RegisterFunction(func.sv_name, decl);
  func.decl = decl;
  ctx.AcquireDpiRuntime().RegisterImport(std::move(func));
}

inline const DpiRtFunction* ImportNamed(DpiRuntime& dpi,
                                        std::string_view sv_name) {
  for (const DpiRtFunction& import : dpi.Imports())
    if (import.sv_name == sv_name) return &import;
  return nullptr;
}
