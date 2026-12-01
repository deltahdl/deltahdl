#include <gtest/gtest.h>

#include <algorithm>
#include <string>

#include "common/diagnostic.h"
#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "helpers_reported_error.h"
#include "simulator/dpi_binding.h"

using namespace delta;

namespace {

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

TEST(DpiImportBinding, AnImportWithALinkageNameIsNotBoundUnderItsSvName) {
  SimFixture f;
  RunWithImportsBound(
      "module t;\n"
      "  import \"DPI-C\" add_seven = function int add7(input int a);\n"
      "  int r;\n"
      "  initial r = add7(35);\n"
      "endmodule\n",
      f, {{"add7", reinterpret_cast<void*>(&AddSeven)}},
      "subclause_35_04_sv_name", "deltahdl-no-such-compiler");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "imported subroutine 'add7' is bound to no foreign implementation", 4,
      "35.5.4"));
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
