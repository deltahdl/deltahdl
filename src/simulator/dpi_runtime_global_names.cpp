#include <string_view>

#include "simulator/dpi_runtime.h"

namespace delta {

namespace {
DpiRuntime* g_foreign_runtime = nullptr;
}  // namespace

void DpiSetForeignRuntime(DpiRuntime* runtime) { g_foreign_runtime = runtime; }

DpiRuntime* DpiForeignRuntime() { return g_foreign_runtime; }

std::string_view DpiGlobalName(const DpiRtFunction& func) {
  return func.c_name.empty() ? func.sv_name : func.c_name;
}

std::string_view DpiGlobalName(const DpiRtExport& exp) {
  return exp.c_name.empty() ? exp.sv_name : exp.c_name;
}

}  // namespace delta
