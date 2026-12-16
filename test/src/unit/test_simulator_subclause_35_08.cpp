#include <gtest/gtest.h>

#include <cstdint>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_in_process.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

TEST(DpiExportedTask, ImportedFunctionCallingExportedTaskIsRejected) {
  DpiRuntime rt;
  DpiRtExport task_export;
  task_export.c_name = "c_task";
  task_export.sv_name = "sv_task";
  task_export.is_task = true;
  rt.RegisterExport(task_export);

  DpiScope sc;
  sc.name = "top";
  rt.EnterContextImportCall("ctx_func_import", sc);

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_task", {}, &result);
  EXPECT_EQ(status, DpiExportCallStatus::kFunctionCallsTask);
}

TEST(DpiExportedTask, ImportedContextTaskCallingExportedTaskIsAllowed) {
  DpiRuntime rt;
  DpiRtExport task_export;
  task_export.c_name = "c_task";
  task_export.sv_name = "sv_task";
  task_export.is_task = true;
  bool ran = false;
  task_export.impl = [&ran](const std::vector<DpiArgValue>&) -> DpiArgValue {
    ran = true;
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterExport(task_export);

  DpiScope sc;
  sc.name = "top";
  rt.EnterContextImportCall("ctx_task_import", sc, true);

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_task", {}, &result);
  EXPECT_EQ(status, DpiExportCallStatus::kOk);
  EXPECT_TRUE(ran);
}

TEST(DpiExportedTask, ImportedFunctionCallingExportedFunctionIsAllowed) {
  DpiRuntime rt;
  DpiRtExport func_export;
  func_export.c_name = "c_func";
  func_export.sv_name = "sv_func";
  func_export.is_task = false;
  rt.RegisterExport(func_export);

  DpiScope sc;
  sc.name = "top";
  rt.EnterContextImportCall("ctx_func_import", sc);

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_func", {}, &result);
  EXPECT_EQ(status, DpiExportCallStatus::kOk);
}

TEST(DpiExportedTask,
     NoncontextFunctionCallingExportedTaskIsRejectedByTaskRule) {
  DpiRuntime rt;
  DpiRtExport task_export;
  task_export.c_name = "c_task";
  task_export.sv_name = "sv_task";
  task_export.is_task = true;
  rt.RegisterExport(task_export);

  rt.EnterNoncontextImportCall("nonctx_func_import");

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_task", {}, &result);
  EXPECT_EQ(status, DpiExportCallStatus::kFunctionCallsTask);
}

TEST(DpiExportedTask, InnermostFunctionFrameInChainRootedAtTaskIsRejected) {
  DpiRuntime rt;
  DpiRtExport task_export;
  task_export.c_name = "c_task";
  task_export.sv_name = "sv_task";
  task_export.is_task = true;
  rt.RegisterExport(task_export);

  DpiScope sc;
  sc.name = "top";
  rt.EnterContextImportCall("task_root", sc, true);
  rt.EnterContextImportCall("func_inner", sc, false);

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_task", {}, &result);
  EXPECT_EQ(status, DpiExportCallStatus::kFunctionCallsTask);
}

TEST(DpiExportedTask, InnermostTaskFrameInChainRootedAtFunctionIsAllowed) {
  DpiRuntime rt;
  DpiRtExport task_export;
  task_export.c_name = "c_task";
  task_export.sv_name = "sv_task";
  task_export.is_task = true;
  bool ran = false;
  task_export.impl = [&ran](const std::vector<DpiArgValue>&) -> DpiArgValue {
    ran = true;
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterExport(task_export);

  DpiScope sc;
  sc.name = "top";
  rt.EnterContextImportCall("func_root", sc, false);
  rt.EnterContextImportCall("task_inner", sc, true);

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_task", {}, &result);
  EXPECT_EQ(status, DpiExportCallStatus::kOk);
  EXPECT_TRUE(ran);
}

TEST(DpiExportedTask, AnExportedTaskYieldsZeroWithNoDisableActive) {
  DpiSetCurrentDisabledState(false);
  DpiRuntime rt;
  DpiRtExport task_export;
  task_export.c_name = "c_task";
  task_export.sv_name = "sv_task";
  task_export.is_task = true;
  task_export.impl = [](const std::vector<DpiArgValue>&) -> DpiArgValue {
    return DpiArgValue::FromInt(77);
  };
  rt.RegisterExport(task_export);

  DpiScope sc;
  sc.name = "top";
  rt.EnterContextImportCall("ctx_task_import", sc, true);

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_task", {}, &result);
  ASSERT_EQ(status, DpiExportCallStatus::kOk);
  EXPECT_EQ(result.AsInt(), 0);
}

TEST(DpiExportedTask, AnExportedTaskYieldsOneWhenADisableIsActiveOnReturn) {
  DpiSetCurrentDisabledState(false);
  DpiRuntime rt;
  DpiRtExport task_export;
  task_export.c_name = "c_task";
  task_export.sv_name = "sv_task";
  task_export.is_task = true;
  task_export.impl = [](const std::vector<DpiArgValue>&) -> DpiArgValue {
    DpiSetCurrentDisabledState(true);
    return DpiArgValue::FromInt(77);
  };
  rt.RegisterExport(task_export);

  DpiScope sc;
  sc.name = "top";
  rt.EnterContextImportCall("ctx_task_import", sc, true);

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_task", {}, &result);
  ASSERT_EQ(status, DpiExportCallStatus::kOk);
  EXPECT_EQ(result.AsInt(), 1);
  DpiSetCurrentDisabledState(false);
}

TEST(DpiExportedTask, AnExportedFunctionYieldsWhatItsBodyReturned) {
  DpiSetCurrentDisabledState(false);
  DpiRuntime rt;
  DpiRtExport func_export;
  func_export.c_name = "c_func";
  func_export.sv_name = "sv_func";
  func_export.impl = [](const std::vector<DpiArgValue>&) -> DpiArgValue {
    return DpiArgValue::FromInt(77);
  };
  rt.RegisterExport(func_export);

  DpiScope sc;
  sc.name = "top";
  rt.EnterContextImportCall("ctx_func_import", sc);

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_func", {}, &result);
  ASSERT_EQ(status, DpiExportCallStatus::kOk);
  EXPECT_EQ(result.AsInt(), 77);
}

TEST(DpiExportedTask, NoncontextTaskImportCallingExportedTaskIsRejected) {
  DpiSetCurrentDisabledState(false);
  DpiRuntime rt;
  DpiRtExport task_export;
  task_export.c_name = "c_task";
  task_export.sv_name = "sv_task";
  task_export.is_task = true;
  bool ran = false;
  task_export.impl = [&ran](const std::vector<DpiArgValue>&) -> DpiArgValue {
    ran = true;
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterExport(task_export);

  rt.EnterNoncontextImportCall("plain_task_import", true);

  DpiArgValue result;
  auto status = rt.CallExportFromImport("sv_task", {}, &result);
  EXPECT_EQ(status, DpiExportCallStatus::kNoncontextChain);
  EXPECT_FALSE(ran);
}

uint64_t VariableValue(SimFixture& f, std::string_view name) {
  auto* var = f.ctx.FindVariable(name);
  return var == nullptr ? ~uint64_t{0} : var->value.ToUint64();
}

TEST(DpiExportedTaskInADesign, AnExportedTaskEnabledFromSvRunsAsBefore) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int n = 0;\n"
      "  int at;\n"
      "  task bump(input int by, output int when);\n"
      "    #4 n = n + by;\n"
      "    when = $time;\n"
      "  endtask\n"
      "  export \"DPI-C\" task bump;\n"
      "  initial bump(6, at);\n"
      "endmodule\n",
      f, "at");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 4u);
  EXPECT_EQ(VariableValue(f, "n"), 6U);
}

TEST(DpiExportedTaskInADesign, AnExportedTaskEnablesAnotherExportedTask) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int n = 0;\n"
      "  int at;\n"
      "  task inner(input int by);\n"
      "    #3 n = n + by;\n"
      "  endtask\n"
      "  task outer(output int when);\n"
      "    inner(5);\n"
      "    inner(6);\n"
      "    when = $time;\n"
      "  endtask\n"
      "  export \"DPI-C\" task inner;\n"
      "  export \"DPI-C\" task outer;\n"
      "  initial outer(at);\n"
      "endmodule\n",
      f, "at");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 6u);
  EXPECT_EQ(VariableValue(f, "n"), 11U);
}

TEST(DpiExportedTaskInADesign, AnImportedTaskWaitsForTheExportedTaskItEnables) {
  SimFixture f;
  int status = -1;
  RunWithForeignFunctions(
      "module t;\n"
      "  int seen, at;\n"
      "  task give(input int by, output int o); #5 o = by + 1; endtask\n"
      "  export \"DPI-C\" task give;\n"
      "  import \"DPI-C\" context task c_enable(output int got);\n"
      "  initial begin c_enable(seen); at = $time; end\n"
      "endmodule\n",
      f, {{"c_enable", [&status](std::vector<DpiArgValue>& args) {
             std::vector<DpiArgValue> written;
             status =
                 ExportCalledFromC(
                     "give", {DpiArgValue::FromInt(6), DpiArgValue::FromInt(0)},
                     &written)
                     .AsInt();
             args[0] = written.at(1);
             return DpiArgValue::FromInt(0);
           }}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(status, 0);
  EXPECT_EQ(VariableValue(f, "seen"), 7u);
  EXPECT_EQ(VariableValue(f, "at"), 5u);
}

}  // namespace
