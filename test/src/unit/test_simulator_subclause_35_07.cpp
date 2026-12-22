#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <utility>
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

DpiArgValue TableFrom(const std::vector<int32_t>& leaves) {
  auto leaf = [&leaves](std::size_t k, DataTypeKind kind) {
    return DpiValueOfKind(DpiArgValue::FromInt(leaves.at(k)), kind);
  };
  auto pair = [&leaf](std::size_t k) {
    return DpiStructOf(
        {leaf(k, DataTypeKind::kByte), leaf(k + 1, DataTypeKind::kShortint)});
  };
  std::vector<DpiArgValue> grid;
  for (std::size_t k = 4; k < 10; ++k) {
    grid.push_back(leaf(k, DataTypeKind::kInt));
  }
  return DpiStructOf(
      {DpiStructOf({pair(0), pair(2)}), DpiStructOf(std::move(grid))});
}

TEST(DpiExportCalledFromADesignsImport, AMembersArraysCrossElementByElement) {
  SimFixture f;
  std::vector<int32_t> given;
  RunWithForeignFunctions(
      "module t;\n"
      "  typedef struct { byte k; shortint v; } pair_t;\n"
      "  typedef struct { pair_t p [1:0]; int m [2][3:1]; } table_t;\n"
      "  function int take(input table_t i, inout table_t io);\n"
      "    io.m[1][3] = i.p[1].v + io.m[0][1];\n"
      "    io.p[0] = i.p[1];\n"
      "    return i.m[1][2];\n"
      "  endfunction\n"
      "  export \"DPI-C\" function take;\n"
      "  import \"DPI-C\" context function void go();\n"
      "  initial go();\n"
      "endmodule\n",
      f, {{"go", [&given](std::vector<DpiArgValue>&) {
             std::vector<DpiArgValue> written;
             const DpiArgValue kResult = ExportCalledFromC(
                 "take",
                 {TableFrom({1, 10, 2, 20, 50, 51, 52, 53, 54, 55}),
                  TableFrom({3, 30, 4, 40, 60, 61, 62, 63, 64, 65})},
                 &written);
             given.push_back(kResult.AsInt());
             VisitDpiLeaves(written.at(1), [&given](DpiArgValue& leaf) {
               given.push_back(leaf.AsInt());
             });
             return DpiArgValue::FromInt(0);
           }}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(given,
            (std::vector<int32_t>{54, 2, 20, 4, 40, 60, 61, 62, 63, 64, 80}));
}

DpiArgValue IntsOf(const std::vector<int32_t>& values) {
  DpiArgValue array;
  array.elements.reserve(values.size());
  for (const int32_t kValue : values) {
    array.elements.push_back(DpiArgValue::FromInt(kValue));
  }
  return array;
}

std::vector<int32_t> IntsIn(const DpiArgValue& array) {
  std::vector<int32_t> values;
  values.reserve(array.elements.size());
  for (const DpiArgValue& element : array.elements) {
    values.push_back(element.AsInt());
  }
  return values;
}

TEST(DpiExportCalledFromADesignsImport, SizedArraysCrossLowestIndexFirst) {
  SimFixture f;
  std::vector<std::vector<int32_t>> given;
  auto call_mix = [&given](const std::vector<DpiArgValue>& args) {
    std::vector<DpiArgValue> written;
    given.push_back({ExportCalledFromC("mix", args, &written).AsInt()});
    given.push_back(IntsIn(written.at(2)));
    given.push_back(IntsIn(written.at(3)));
  };
  RunWithForeignFunctions(
      "module t;\n"
      "  function automatic int mix(input int a [3], input int m [2][1:3],\n"
      "      output int o [2], inout int g [1:2][2]);\n"
      "    o[0] = a[2] - m[1][3]; o[1] = m[0][1];\n"
      "    g[1][1] = g[2][0] + a[0];\n"
      "    return a[1] + m[1][1];\n"
      "  endfunction\n"
      "  export \"DPI-C\" function mix;\n"
      "  import \"DPI-C\" context function void go();\n"
      "  initial go();\n"
      "endmodule\n",
      f, {{"go", [&call_mix](std::vector<DpiArgValue>&) {
             call_mix({IntsOf({1, 20, 300}), IntsOf({10, 11, 12, 13, 14, 15}),
                       IntsOf({0, 0}), IntsOf({5, 6, 7, 9})});
             call_mix({IntsOf({2, 30, 400}), IntsOf({20, 21, 22, 23, 24, 25}),
                       IntsOf({0, 0}), IntsOf({1, 2, 3, 4})});
             return DpiArgValue::FromInt(0);
           }}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(given,
            (std::vector<std::vector<int32_t>>{
                {33}, {285, 10}, {5, 8, 7, 9}, {53}, {375, 20}, {1, 5, 3, 4}}));
}

}  // namespace
