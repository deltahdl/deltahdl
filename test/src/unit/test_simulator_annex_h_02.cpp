#include <gtest/gtest.h>

#include <vector>

#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

DpiExportCallStatus CallExportedTaskFromDeclaredImport(bool import_is_task) {
  DpiRuntime rt;
  DpiRtExport task_export;
  task_export.c_name = "c_task";
  task_export.sv_name = "sv_task";
  task_export.is_task = true;
  task_export.scope_name = "top";
  task_export.impl = [](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterExport(task_export);

  DpiRtFunction import;
  import.c_name = "c_caller";
  import.sv_name = "sv_caller";
  import.is_context = true;
  import.is_task = import_is_task;
  import.impl = [](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(import);

  DpiScope scope;
  scope.name = "top";
  rt.EnterDeclaredImportCall("sv_caller", scope);
  DpiArgValue result;
  return rt.CallExportFromImport("sv_task", {}, &result);
}

TEST(DpiSubroutineKinds, TheDeclarationSaysWhetherTheImportIsATask) {
  EXPECT_EQ(CallExportedTaskFromDeclaredImport(true), DpiExportCallStatus::kOk);
  EXPECT_EQ(CallExportedTaskFromDeclaredImport(false),
            DpiExportCallStatus::kFunctionCallsTask);
}

}  // namespace
