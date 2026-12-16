#include <gtest/gtest.h>

#include <cstdint>
#include <map>
#include <string>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"

using namespace delta;

namespace {

int One() { return 1; }
int Two() { return 2; }
int Three() { return 3; }

int GiveOne(int* o) {
  *o = 1;
  return 0;
}

int GiveTwo(int* o) {
  *o = 2;
  return 0;
}

int OneOf(int x) { return x + 1; }
int TwoOf(int x) { return x + 2; }

constexpr const char* kOne = "  import \"DPI-C\" f_one = function int f();\n";
constexpr const char* kTwo = "  import \"DPI-C\" f_two = function int f();\n";
constexpr const char* kThree =
    "  import \"DPI-C\" f_three = function int f();\n";

constexpr const char* kTop =
    "module top;\n"
    "  int r1, r2, r3;\n";

constexpr const char* kTwoPackages =
    "package p1;\n"
    "  import \"DPI-C\" f_one = function int f();\n"
    "  function int through(); return f(); endfunction\n"
    "endpackage\n"
    "package p2;\n"
    "  import \"DPI-C\" f_two = function int f();\n"
    "  function int through(); return f(); endfunction\n"
    "endpackage\n";

void ExpectResults(const std::string& src, uint64_t r1, uint64_t r2,
                   uint64_t r3 = 0) {
  SCOPED_TRACE(src);
  SimFixture f;
  RunWithImportsBound(src, f,
                      {{"f_one", CAddress(&One)},
                       {"f_two", CAddress(&Two)},
                       {"f_three", CAddress(&Three)},
                       {"t_one", CAddress(&GiveOne)},
                       {"t_two", CAddress(&GiveTwo)},
                       {"g_one", CAddress(&OneOf)},
                       {"g_two", CAddress(&TwoOf)}},
                      "subclause_35_05_04_scopes");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(DesignValue(f, "r1"), r1);
  EXPECT_EQ(DesignValue(f, "r2"), r2);
  EXPECT_EQ(DesignValue(f, "r3"), r3);
}

TEST(DpiImportOfEachScope, TwoModulesDeclareTheirOwn) {
  ExpectResults(std::string("module a;\n") + kOne +
                    "  initial top.r1 = f();\n"
                    "endmodule\n"
                    "module b;\n" +
                    kTwo +
                    "  initial top.r2 = f();\n"
                    "endmodule\n" +
                    kTop +
                    "  a a0();\n"
                    "  b b0();\n"
                    "endmodule\n",
                1, 2);
}

TEST(DpiImportOfEachScope, AModulesOwnComesBeforeAPackages) {
  ExpectResults(std::string(kTwoPackages) +
                    "module a;\n"
                    "  import p1::*;\n"
                    "  initial top.r1 = f();\n"
                    "endmodule\n"
                    "module b;\n"
                    "  import p1::*;\n" +
                    kTwo +
                    "  initial top.r2 = f();\n"
                    "endmodule\n" +
                    kTop +
                    "  a a0();\n"
                    "  b b0();\n"
                    "endmodule\n",
                1, 2);
}

TEST(DpiImportOfEachScope, AModulesOwnComesBeforeTheCompilationUnits) {
  ExpectResults(std::string(kOne) +
                    "module a;\n"
                    "  initial top.r1 = f();\n"
                    "endmodule\n"
                    "module b;\n" +
                    kTwo +
                    "  initial begin top.r2 = f(); top.r3 = $unit::f(); end\n"
                    "endmodule\n" +
                    kTop +
                    "  a a0();\n"
                    "  b b0();\n"
                    "endmodule\n",
                1, 2, 1);
}

TEST(DpiImportOfEachScope, AnInterfaceAndAProgramDeclareTheirOwn) {
  ExpectResults(std::string("interface i;\n") + kOne +
                    "  initial top.r1 = f();\n"
                    "endinterface\n"
                    "program g;\n" +
                    kTwo +
                    "  initial top.r2 = f();\n"
                    "endprogram\n" +
                    kTop + kThree +
                    "  i i0();\n"
                    "  g g0();\n"
                    "  initial r3 = f();\n"
                    "endmodule\n",
                1, 2, 3);
}

TEST(DpiImportOfEachScope, TwoPackagesAreImportedByWildcardAndByName) {
  ExpectResults(std::string(kTwoPackages) +
                    "module a;\n"
                    "  import p1::*;\n"
                    "  initial top.r1 = f();\n"
                    "endmodule\n"
                    "module b;\n"
                    "  import p2::f;\n"
                    "  initial top.r2 = f();\n"
                    "endmodule\n" +
                    kTop +
                    "  a a0();\n"
                    "  b b0();\n"
                    "endmodule\n",
                1, 2);
}

TEST(DpiImportOfEachScope, EachPackagesIsNamedThroughItsPackage) {
  ExpectResults(std::string(kTwoPackages) + kTop +
                    "  initial begin r1 = p1::f(); r2 = p2::f(); end\n"
                    "endmodule\n",
                1, 2);
}

TEST(DpiImportOfEachScope, APackagesFunctionCallsItsPackages) {
  ExpectResults(std::string(kTwoPackages) + kTop + kThree +
                    "  initial begin\n"
                    "    r1 = p1::through(); r2 = p2::through(); r3 = f();\n"
                    "  end\n"
                    "endmodule\n",
                1, 2, 3);
}

TEST(DpiImportOfEachScope, AnOrdinaryFunctionOfAnotherModuleIsNoNamesake) {
  ExpectResults(std::string("module a;\n"
                            "  function int f(); return 10; endfunction\n"
                            "  initial top.r1 = f();\n"
                            "endmodule\n"
                            "module b;\n") +
                    kTwo +
                    "  initial top.r2 = f();\n"
                    "endmodule\n"
                    "module c;\n"
                    "  function int f(); return 30; endfunction\n"
                    "  initial top.r3 = f();\n"
                    "endmodule\n" +
                    kTop +
                    "  a a0();\n"
                    "  b b0();\n"
                    "  c c0();\n"
                    "endmodule\n",
                10, 2, 30);
}

TEST(DpiImportOfEachScope, EachGenerateBlockDeclaresItsOwn) {
  ExpectResults(std::string(kTop) + kThree + "  if (1) begin : g\n" + kOne +
                    "    initial r1 = f();\n"
                    "  end\n"
                    "  if (1) begin : h\n" +
                    kTwo +
                    "    if (1) begin : k\n"
                    "      initial r2 = f();\n"
                    "    end\n"
                    "  end\n"
                    "  initial r3 = f();\n"
                    "endmodule\n",
                1, 2, 3);
}

TEST(DpiImportOfEachScope, AGenerateBlocksIsNamedThroughTheBlock) {
  ExpectResults(std::string(kTop) + "  if (1) begin : g\n" + kOne +
                    "  end\n"
                    "  for (genvar i = 0; i < 2; i++) begin : h\n" +
                    kTwo +
                    "  end\n"
                    "  initial begin r1 = g.f(); r2 = h[1].f(); end\n"
                    "endmodule\n",
                1, 2);
}

TEST(DpiImportOfEachScope, ATaskIsFoundByItsScopeToo) {
  ExpectResults(std::string("module a;\n"
                            "  import \"DPI-C\" t_one = task t(output int o);\n"
                            "  initial t(top.r1);\n"
                            "endmodule\n"
                            "module b;\n"
                            "  import \"DPI-C\" t_two = task t(output int o);\n"
                            "  initial t(top.r2);\n"
                            "endmodule\n") +
                    kTop +
                    "  a a0();\n"
                    "  b b0();\n"
                    "  initial #1 a0.t(r3);\n"
                    "endmodule\n",
                1, 2, 1);
}

TEST(DpiImportOfEachScope, APureImportsResultIsNotAnothersOfItsName) {
  ExpectResults(
      std::string(
          "module a;\n"
          "  import \"DPI-C\" pure g_one = function int f(input int x);\n"
          "  initial top.r1 = f(10);\n"
          "endmodule\n"
          "module b;\n"
          "  import \"DPI-C\" pure g_two = function int f(input int x);\n"
          "  initial top.r2 = f(10);\n"
          "endmodule\n") +
          kTop +
          "  a a0();\n"
          "  b b0();\n"
          "endmodule\n",
      11, 12);
}

TEST(DpiImportOfEachScope, AnInstanceReachesItsInstantiatingModules) {
  ExpectResults(std::string("module leaf(output int o);\n"
                            "  initial #1 o = f();\n"
                            "endmodule\n"
                            "module a(output int o);\n") +
                    kOne +
                    "  leaf l(o);\n"
                    "endmodule\n"
                    "module b(output int o);\n" +
                    kTwo +
                    "  leaf l(o);\n"
                    "endmodule\n" +
                    kTop +
                    "  a a0(r1);\n"
                    "  b b0(r2);\n"
                    "endmodule\n",
                1, 2);
}

}  // namespace
