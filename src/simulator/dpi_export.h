#ifndef DELTA_SIMULATOR_DPI_EXPORT_H_
#define DELTA_SIMULATOR_DPI_EXPORT_H_

#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "parser/ast_module.h"
#include "simulator/sim_context.h"

namespace delta {

std::string DpiInstanceScopeName(std::string_view prefix,
                                 const SimContext& ctx);

void RegisterModuleDpiExports(const RtlirModule* mod, std::string_view prefix,
                              SimContext& ctx);

void RegisterScopeDpiExports(const std::vector<ModuleItem*>& items,
                             std::string_view scope, SimContext& ctx);

}  // namespace delta

#endif
