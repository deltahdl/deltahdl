#ifndef DELTA_SIMULATOR_DPI_BINDING_H_
#define DELTA_SIMULATOR_DPI_BINDING_H_

#include <filesystem>
#include <functional>
#include <string>
#include <system_error>

#include "common/diagnostic.h"
#include "simulator/dpi_runtime.h"
#include "simulator/sim_context.h"

namespace delta {

using DpiSymbolLookup = std::function<void*(const std::string&)>;

using DpiWorkDir = std::function<std::filesystem::path(std::error_code&)>;

void BindImport(DpiRtFunction& import, void* symbol, void* trampoline);

void BindDpiImports(DpiRuntime& dpi, const DpiSymbolLookup& lookup,
                    const DpiWorkDir& work_dir, const std::string& compiler,
                    DiagEngine& diag);

void BindDesignDpiImports(SimContext& ctx);

}  // namespace delta

#endif
