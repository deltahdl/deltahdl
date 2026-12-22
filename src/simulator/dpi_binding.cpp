#include "simulator/dpi_binding.h"

#include <unistd.h>

#include <cstddef>
#include <filesystem>
#include <memory>
#include <string>
#include <string_view>
#include <system_error>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_call.h"
#include "simulator/dpi_runtime.h"
#include "simulator/shared_library.h"
#include "simulator/sim_context.h"

namespace delta {

void BindImport(DpiRtFunction& import, void* symbol, void* trampoline) {
  auto function = std::make_shared<const DpiCFunction>(DpiCFunction{
      import.args, import.return_type, reinterpret_cast<void (*)()>(symbol),
      reinterpret_cast<DpiCTrampoline>(trampoline)});
  import.arg_impl = [function](std::vector<DpiArgValue>& args) {
    return CallDpiCFunction(*function, args);
  };
  import.impl = [function](const std::vector<DpiArgValue>& args) {
    std::vector<DpiArgValue> copy = args;
    return CallDpiCFunction(*function, copy);
  };
}

namespace {

struct DpiExportBinding {
  DpiRuntime* dpi = nullptr;
  std::vector<const DpiRtExport*> exports;
  DiagEngine* diag = nullptr;
};

DpiExportBinding& ExportBinding() {
  static DpiExportBinding binding;
  return binding;
}

void ReportRefusedExportCall(DpiExportCallStatus status, const DpiRtExport& exp,
                             const DpiRuntime& dpi, DiagEngine& diag) {
  const std::string kExport(exp.sv_name);
  const std::string kImport(dpi.CurrentImportName());
  switch (status) {
    case DpiExportCallStatus::kFunctionCallsTask:
      diag.Error(SourceLoc::None(),
                 "exported task '" + kExport +
                     "' enabled from imported function '" + kImport + "'",
                 Subclause("35.8"));
      break;
    case DpiExportCallStatus::kNoncontextChain:
      diag.Error(SourceLoc::None(),
                 "exported subroutine '" + kExport +
                     "' called from imported subroutine '" + kImport +
                     "', which is not declared context",
                 Subclause("35.5.3"));
      break;
    case DpiExportCallStatus::kScopeMismatch:
      diag.Error(SourceLoc::None(),
                 "exported subroutine '" + kExport +
                     "' called in a scope that declares no export of it",
                 Subclause("35.5.3"));
      break;
    default:
      break;
  }
}

void DpiExportEntry(int index, void** args, void* result) {
  const DpiExportBinding& binding = ExportBinding();
  const auto kIndex = static_cast<std::size_t>(index);
  if (kIndex >= binding.exports.size()) return;
  const DpiRtExport& exp = *binding.exports[kIndex];
  const DataTypeKind kResult =
      exp.is_task ? DataTypeKind::kInt : exp.return_type;
  std::vector<DpiArgValue> values;
  values.reserve(exp.args.size());
  for (std::size_t i = 0; i < exp.args.size(); ++i) {
    values.push_back(exp.args[i].direction == Direction::kOutput
                         ? DpiArgValue{}
                         : DpiValueOfCObject(exp.args[i], args[i]));
  }
  DpiArgValue returned;
  std::vector<DpiArgValue> written;
  const DpiExportCallStatus kStatus = binding.dpi->CallExportFromImport(
      exp.sv_name, values, &returned, &written);
  if (kStatus != DpiExportCallStatus::kOk) {
    ReportRefusedExportCall(kStatus, exp, *binding.dpi, *binding.diag);
    DpiStoreResultInCObject(kResult, DpiArgValue::FromInt(0), result);
    return;
  }
  for (std::size_t i = 0; i < written.size(); ++i) {
    if (exp.args[i].direction != Direction::kInput) {
      DpiStoreInCObject(exp.args[i], written[i], args[i]);
    }
  }
  DpiStoreResultInCObject(kResult, returned, result);
}

}  // namespace

std::vector<const DpiRtExport*> CallableDpiExports(DpiRuntime& dpi) {
  std::vector<const DpiRtExport*> exports;
  std::unordered_set<std::string_view> names;
  for (const DpiRtExport& exp : dpi.Exports()) {
    if (!DpiExportNotCallableFromC(exp).empty()) continue;
    if (!names.insert(DpiGlobalName(exp)).second) continue;
    exports.push_back(&exp);
  }
  return exports;
}

DpiCExportEntry BindDpiExports(DpiRuntime& dpi,
                               std::vector<const DpiRtExport*> exports,
                               DiagEngine& diag) {
  ExportBinding() = DpiExportBinding{&dpi, std::move(exports), &diag};
  return &DpiExportEntry;
}

void BindDpiImports(DpiRuntime& dpi, const DpiSymbolLookup& lookup,
                    const std::filesystem::path& work_dir,
                    const std::string& compiler, DiagEngine& diag) {
  ExportBinding() = DpiExportBinding{};
  std::vector<DpiRtFunction*> callable;
  std::vector<void*> symbols;
  std::vector<std::string> names;
  for (DpiRtFunction& import : dpi.Imports()) {
    void* symbol = lookup(std::string(DpiGlobalName(import)));
    if (symbol == nullptr) continue;
    import.unbound_reason = DpiImportNotCallableInC(import);
    if (!import.unbound_reason.empty()) continue;
    names.push_back(DpiCTrampolineName(callable.size()));
    callable.push_back(&import);
    symbols.push_back(symbol);
  }
  std::vector<const DpiRtExport*> exports = CallableDpiExports(dpi);
  if (callable.empty() && exports.empty()) return;
  if (!exports.empty()) names.push_back(DpiCExportEntrySetterName());
  SharedLibraryLoad calls;
  std::error_code ec;
  const std::filesystem::path kTemporary =
      std::filesystem::temp_directory_path(ec);
  if (ec) {
    calls.error = "cannot find the folder for temporary files: " + ec.message();
  } else {
    calls = BuildAndLoadCSharedLibrary(
        DpiCTrampolineSource({callable.begin(), callable.end()}) +
            DpiCForwarderSource(exports),
        kTemporary / work_dir, compiler, names);
  }
  if (!calls.error.empty()) {
    diag.Error(SourceLoc::None(),
               "the calls into C of the design's imported subroutines could "
               "not be built: " +
                   calls.error,
               Subclause::None());
    for (DpiRtFunction* import : callable) {
      import->unbound_reason = "its call into C could not be built";
    }
    return;
  }
  for (std::size_t i = 0; i < callable.size(); ++i) {
    BindImport(*callable[i], symbols[i], calls.symbols[i]);
  }
  if (exports.empty()) return;
  reinterpret_cast<void (*)(DpiCExportEntry)>(calls.symbols.back())(
      BindDpiExports(dpi, std::move(exports), diag));
}

void BindDesignDpiImports(SimContext& ctx) {
  DpiRuntime* dpi = ctx.GetDpiRuntime();
  if (dpi == nullptr) return;
  BindDpiImports(*dpi, GlobalSymbol, "deltahdl-dpi-" + std::to_string(getpid()),
                 "cc", ctx.GetDiag());
}

}  // namespace delta
