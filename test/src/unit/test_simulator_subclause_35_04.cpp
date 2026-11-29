#include <gtest/gtest.h>

#include <algorithm>
#include <string>

#include "common/diagnostic.h"
#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "helpers_reported_error.h"
#include "simulator/dpi_binding.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

DpiRtFunction MakeImport(const char* c_name, const char* sv_name) {
  DpiRtFunction func;
  func.c_name = c_name;
  func.sv_name = sv_name;
  return func;
}

DpiRtExport MakeExport(const char* c_name, const char* sv_name) {
  DpiRtExport exp;
  exp.c_name = c_name;
  exp.sv_name = sv_name;
  return exp;
}

TEST(DpiGlobalNameSpace, AnImportResolvesToTheSymbolItsLinkageNameNames) {
  DpiRuntime rt;
  rt.RegisterImport(MakeImport("c_add", "sv_add"));
  const auto* found = rt.FindImportByGlobalName("c_add");
  ASSERT_NE(found, nullptr);
  EXPECT_EQ(found->sv_name, "sv_add");
}

TEST(DpiGlobalNameSpace, AnImportWithNoLinkageNameResolvesUnderItsSvName) {
  DpiRuntime rt;
  rt.RegisterImport(MakeImport("", "sv_plain"));
  EXPECT_NE(rt.FindImportByGlobalName("sv_plain"), nullptr);
}

TEST(DpiGlobalNameSpace, TheSystemVerilogNameIsNotAGlobalName) {
  DpiRuntime rt;
  rt.RegisterImport(MakeImport("c_add", "sv_add"));
  EXPECT_EQ(rt.FindImportByGlobalName("sv_add"), nullptr);
  EXPECT_NE(rt.FindImport("sv_add"), nullptr);
  EXPECT_EQ(rt.FindImport("c_add"), nullptr);
}

TEST(DpiGlobalNameSpace, TwoImportsNamingOneSubroutineResolveToOneSymbol) {
  DpiRuntime rt;
  rt.RegisterImport(MakeImport("c_add", "sv_add"));
  rt.RegisterImport(MakeImport("c_add", "sv_plus"));
  EXPECT_EQ(rt.ImportCount(), 2U);
  EXPECT_EQ(rt.GlobalNameCount(), 1U);
}

TEST(DpiGlobalNameSpace, TheFirstDeclarationOfASymbolIsTheOneItResolvesTo) {
  DpiRuntime rt;
  rt.RegisterImport(MakeImport("c_add", "sv_add"));
  rt.RegisterImport(MakeImport("c_add", "sv_plus"));
  const auto* found = rt.FindImportByGlobalName("c_add");
  ASSERT_NE(found, nullptr);
  EXPECT_EQ(found->sv_name, "sv_add");
}

TEST(DpiGlobalNameSpace, AnExportDefinesTheSymbolItsLinkageNameNames) {
  DpiRuntime rt;
  rt.RegisterExport(MakeExport("c_ready", "sv_ready"));
  const auto* found = rt.FindExportByGlobalName("c_ready");
  ASSERT_NE(found, nullptr);
  EXPECT_EQ(found->sv_name, "sv_ready");
  EXPECT_EQ(rt.FindExportByGlobalName("sv_ready"), nullptr);
}

TEST(DpiGlobalNameSpace, ImportsAndExportsResolveIntoOneNameSpace) {
  DpiRuntime rt;
  rt.RegisterImport(MakeImport("c_add", "sv_add"));
  rt.RegisterExport(MakeExport("c_ready", "sv_ready"));
  EXPECT_TRUE(rt.HasGlobalName("c_add"));
  EXPECT_TRUE(rt.HasGlobalName("c_ready"));
  EXPECT_EQ(rt.GlobalNameCount(), 2U);
}

TEST(DpiGlobalNameSpace, ANameNoDeclarationResolvedToIsNotInTheNameSpace) {
  DpiRuntime rt;
  rt.RegisterImport(MakeImport("c_add", "sv_add"));
  EXPECT_FALSE(rt.HasGlobalName("c_absent"));
  EXPECT_FALSE(rt.HasGlobalName("sv_add"));
}

int AddSeven(int a) { return a + 7; }

TEST(DpiImportBinding, AnImportWithNoSymbolIsLeftForItsCallToReport) {
  SimFixture f;
  RunWithImportsBound(
      "module t;\n"
      "  import \"DPI-C\" function int add7(input int a);\n"
      "  int r;\n"
      "  initial r = add7(35);\n"
      "endmodule\n",
      f, {}, "subclause_35_04_no_symbol", "deltahdl-no-such-compiler");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "imported subroutine 'add7' is bound to no foreign implementation", 4,
      "35.5.4"));
  EXPECT_TRUE(std::none_of(f.diag.Diagnostics().begin(),
                           f.diag.Diagnostics().end(), [](const Diagnostic& d) {
                             return d.message.find("could not be built") !=
                                    std::string::npos;
                           }));
}

TEST(DpiImportBinding, AFormalWithNoCLayoutHereIsNamedAtTheCall) {
  SimFixture f;
  RunWithImportsBound(
      "module t;\n"
      "  function int two(); return 2; endfunction\n"
      "  import \"DPI-C\" function int sum_sized(input int a [two()]);\n"
      "  int arr [2] = '{1, 2};\n"
      "  int r;\n"
      "  initial r = sum_sized(arr);\n"
      "endmodule\n",
      f, {{"sum_sized", reinterpret_cast<void*>(&AddSeven)}},
      "subclause_35_04_no_layout");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "imported subroutine 'sum_sized' is bound to no "
                            "foreign implementation: deltahdl does not yet "
                            "lay out in C the type of its formal 'a'",
                            6, "35.5.4"));
}

TEST(DpiImportBinding, ARunWithNoImportBindsNothing) {
  SimFixture f;
  BindDesignDpiImports(f.ctx);
  EXPECT_EQ(f.ctx.GetDpiRuntime(), nullptr);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

}  // namespace
