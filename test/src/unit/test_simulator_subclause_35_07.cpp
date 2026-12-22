#include <gtest/gtest.h>

#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_design_call.h"
#include "helpers_dpi_export_from_import.h"
#include "helpers_dpi_in_process.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

TEST(DpiRuntime, NoExportIsFoundForAnUndeclaredName) {
  DpiRuntime rt;
  DpiRtExport exp;
  exp.c_name = "c_callback";
  exp.sv_name = "sv_callback";
  rt.RegisterExport(exp);

  EXPECT_EQ(rt.FindExport("missing"), nullptr);
}

TEST(DpiRuntime, RegisterExportAndCall) {
  DpiRuntime rt;
  DpiRtExport exp;
  exp.c_name = "c_callback";
  exp.sv_name = "sv_callback";
  exp.impl = [](const std::vector<DpiArgValue>& args) -> DpiArgValue {
    return DpiArgValue::FromInt(args[0].AsInt() * 2);
  };
  rt.RegisterExport(exp);

  EXPECT_EQ(rt.Exports().size(), 1u);
  EXPECT_NE(rt.FindExport("sv_callback"), nullptr);

  DpiArgValue result =
      CalledFromAContextImport(rt, "sv_callback", {DpiArgValue::FromInt(21)});
  EXPECT_EQ(result.AsInt(), 42);
}

TEST(DpiRuntime, RegisteredExportIsAlwaysContext) {
  DpiRuntime rt;
  DpiRtExport exp;
  exp.c_name = "c_callback";
  exp.sv_name = "sv_callback";
  exp.is_context = false;
  rt.RegisterExport(exp);

  const auto* stored = rt.FindExport("sv_callback");
  ASSERT_NE(stored, nullptr);
  EXPECT_TRUE(stored->is_context);
}

TEST(DpiExportedFunctionInADesign, ACallToAnExportedFunctionReturnsItsResult) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int x;\n"
      "  function int five();\n"
      "    return 5;\n"
      "  endfunction\n"
      "  export \"DPI-C\" function five;\n"
      "  initial x = five();\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 5u);
}

TEST(DpiExportedFunctionInADesign, AnExportedFunctionStillReadsItsArguments) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int x;\n"
      "  function int twice(input int v);\n"
      "    return v + v;\n"
      "  endfunction\n"
      "  export \"DPI-C\" function twice;\n"
      "  initial x = twice(21);\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(DpiExportedFunctionInADesign, AnOutputFormalIsStillWrittenBack) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a;\n"
      "  function int f(input int x, output int o);\n"
      "    o = x * 3;\n"
      "    return x;\n"
      "  endfunction\n"
      "  export \"DPI-C\" function f;\n"
      "  initial void'(f(7, a));\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 21u);
}

TEST(DpiExportedFunctionInADesign, APackageCallIsUnchangedByTheExport) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "package pk;\n"
      "  function int f(input int x); return x + 100; endfunction\n"
      "  export \"DPI-C\" function f;\n"
      "endpackage\n"
      "module t;\n"
      "  int x;\n"
      "  initial x = pk::f(5);\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 105u);
}

TEST(DpiExportedFunctionInADesign, AnInterfaceCallIsUnchangedByTheExport) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "interface i;\n"
      "  function int f(input int x); return x + 200; endfunction\n"
      "  export \"DPI-C\" function f;\n"
      "endinterface\n"
      "module t;\n"
      "  i u();\n"
      "  int x;\n"
      "  initial x = u.f(5);\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 205u);
}

TEST(DpiExportCalledFromADesignsImport, RealsCrossByTheirValuesBothWays) {
  SimFixture f;
  std::vector<double> given;
  RunWithForeignFunctions(
      "module t;\n"
      "  function real scale(input real r, input shortreal s,\n"
      "      output real ro, inout shortreal so);\n"
      "    ro = r * 2; so = so + s;\n"
      "    return r + 0.25;\n"
      "  endfunction\n"
      "  export \"DPI-C\" function scale;\n"
      "  import \"DPI-C\" context function void go();\n"
      "  initial go();\n"
      "endmodule\n",
      f, {{"go", [&given](std::vector<DpiArgValue>&) {
             for (const double kReal : {2.25, -0.5}) {
               std::vector<DpiArgValue> written;
               const DpiArgValue kResult = ExportCalledFromC(
                   "scale",
                   {DpiArgValue::FromReal(kReal),
                    DpiValueOfKind(DpiArgValue::FromReal(0.75),
                                   DataTypeKind::kShortreal),
                    DpiArgValue::FromReal(0.0),
                    DpiValueOfKind(DpiArgValue::FromReal(0.5),
                                   DataTypeKind::kShortreal)},
                   &written);
               given.push_back(kResult.AsReal());
               given.push_back(written.at(2).AsReal());
               given.push_back(written.at(3).AsReal());
             }
             return DpiArgValue::FromInt(0);
           }}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(given, (std::vector<double>{2.5, 4.5, 1.25, -0.25, -1.0, 1.25}));
}

}  // namespace
