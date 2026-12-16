#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_scope_names.h"

using namespace delta;

namespace {

TEST(QualifiedNameOfAContext, ANestedInstanceIsNamedInFull) {
  const std::vector<std::string> kSeen = ScopeNamesOfRun(
      "module leaf;\n"
      "  import \"DPI-C\" context function int see_scope();\n"
      "  int r;\n"
      "  initial r = see_scope();\n"
      "endmodule\n"
      "module mid;\n"
      "  leaf u_leaf();\n"
      "endmodule\n"
      "module nest;\n"
      "  mid u_mid();\n"
      "endmodule\n",
      "annex_h_09_02_nested");
  EXPECT_EQ(kSeen, (std::vector<std::string>{"nest.u_mid.u_leaf"}));
}

TEST(QualifiedNameOfAContext, ATopModuleIsNamedByItself) {
  const std::vector<std::string> kSeen = ScopeNamesOfRun(
      "module lone;\n"
      "  import \"DPI-C\" context function int see_scope();\n"
      "  int r;\n"
      "  initial r = see_scope();\n"
      "endmodule\n",
      "annex_h_09_02_lone");
  EXPECT_EQ(kSeen, (std::vector<std::string>{"lone"}));
}

TEST(QualifiedNameOfAContext, AConditionalGenerateBlockIsNamedInFull) {
  const std::vector<std::string> kSeen = ScopeNamesOfRun(
      "module leaf;\n"
      "  if (1) begin : g_blk\n"
      "  import \"DPI-C\" context function int see_scope();\n"
      "  int r;\n"
      "  initial r = see_scope();\n"
      "  end\n"
      "endmodule\n"
      "module cgen;\n"
      "  leaf u_mid();\n"
      "endmodule\n",
      "annex_h_09_02_conditional");
  EXPECT_EQ(kSeen, (std::vector<std::string>{"cgen.u_mid.g_blk"}));
}

TEST(QualifiedNameOfAContext, ACaseGenerateBlockIsNamedInFull) {
  const std::vector<std::string> kSeen = ScopeNamesOfRun(
      "module kgen;\n"
      "  case (2)\n"
      "    1: begin : g_one end\n"
      "    2: begin : g_two\n"
      "  import \"DPI-C\" context function int see_scope();\n"
      "  int r;\n"
      "  initial r = see_scope();\n"
      "    end\n"
      "  endcase\n"
      "endmodule\n",
      "annex_h_09_02_case");
  EXPECT_EQ(kSeen, (std::vector<std::string>{"kgen.g_two"}));
}

TEST(QualifiedNameOfAContext, EachLoopGenerateBlockIsNamedWithItsIndex) {
  const std::vector<std::string> kSeen = ScopeNamesOfRun(
      "module lgen;\n"
      "  for (genvar i = 4; i < 6; i++) begin : g\n"
      "  import \"DPI-C\" context function int see_scope();\n"
      "  int r;\n"
      "  initial #i r = see_scope();\n"
      "  end\n"
      "endmodule\n",
      "annex_h_09_02_loop");
  EXPECT_EQ(kSeen, (std::vector<std::string>{"lgen.g[4]", "lgen.g[5]"}));
}

TEST(QualifiedNameOfAContext, AnUnnamedGenerateBlockHasItsExternalName) {
  const std::vector<std::string> kSeen = ScopeNamesOfRun(
      "module ugen;\n"
      "  int r;\n"
      "  if (1) begin\n"
      "    import \"DPI-C\" context function int see_scope();\n"
      "    initial r = see_scope();\n"
      "  end\n"
      "endmodule\n",
      "annex_h_09_02_unnamed");
  EXPECT_EQ(kSeen, (std::vector<std::string>{"ugen.genblk1"}));
}

TEST(QualifiedNameOfAContext, AGenerateBlocksImportKeepsItsBlockElsewhere) {
  const std::vector<std::string> kSeen = ScopeNamesOfRun(
      "module leaf;\n"
      "  for (genvar i = 4; i < 6; i++) begin : g\n"
      "    import \"DPI-C\" context function int see_scope();\n"
      "  end\n"
      "endmodule\n"
      "module ogen;\n"
      "  int r;\n"
      "  leaf u();\n"
      "  initial begin r = u.g[5].see_scope(); r = u.g[4].see_scope(); end\n"
      "endmodule\n",
      "annex_h_09_02_block_elsewhere");
  EXPECT_EQ(kSeen, (std::vector<std::string>{"ogen.u.g[5]", "ogen.u.g[4]"}));
}

TEST(QualifiedNameOfAContext, AnInterfaceInstanceIsNamedInFull) {
  const std::vector<std::string> kSeen = ScopeNamesOfRun(
      "interface bus;\n"
      "  import \"DPI-C\" context function int see_scope();\n"
      "  int r;\n"
      "  initial r = see_scope();\n"
      "endinterface\n"
      "module itop;\n"
      "  bus u_if();\n"
      "endmodule\n",
      "annex_h_09_02_interface");
  EXPECT_EQ(kSeen, (std::vector<std::string>{"itop.u_if"}));
}

TEST(QualifiedNameOfAContext, AProgramInstanceIsNamedInFull) {
  const std::vector<std::string> kSeen = ScopeNamesOfRun(
      "program prog;\n"
      "  import \"DPI-C\" context function int see_scope();\n"
      "  int r;\n"
      "  initial r = see_scope();\n"
      "endprogram\n"
      "module ptop;\n"
      "  prog u_p();\n"
      "endmodule\n",
      "annex_h_09_02_program");
  EXPECT_EQ(kSeen, (std::vector<std::string>{"ptop.u_p"}));
}

std::vector<std::string> NamesSeenByTwoCallers(const std::string& declaration,
                                               const std::string& callee) {
  std::string src = declaration;
  src += "module caller;\n  int r;\n  initial r = ";
  src += callee;
  src +=
      "();\nendmodule\n"
      "module ctwo;\n  caller i1();\n  caller i2();\nendmodule\n";
  return ScopeNamesOfRun(src, "annex_h_09_02_two_callers");
}

TEST(QualifiedNameOfAContext, APackagesImportHasThePackagesContext) {
  const std::vector<std::string> kSeen = NamesSeenByTwoCallers(
      "package pk;\n"
      "  import \"DPI-C\" context function int see_scope();\n"
      "endpackage\n",
      "pk::see_scope");
  ASSERT_EQ(kSeen.size(), 2u);
  EXPECT_EQ(kSeen[0].substr(0, 2), "pk");
  EXPECT_EQ(kSeen[0], kSeen[1]);
}

TEST(QualifiedNameOfAContext,
     ACompilationUnitsImportHasOneContextForEveryCaller) {
  const std::vector<std::string> kSeen = NamesSeenByTwoCallers(
      "import \"DPI-C\" context function int see_scope();\n", "see_scope");
  ASSERT_EQ(kSeen.size(), 2u);
  EXPECT_EQ(kSeen[0], kSeen[1]);
}

int CallPlaceExport(int a) {
  auto place_f = NamedExport<int (*)(int)>("place_f");
  return place_f == nullptr ? -1 : place_f(a) + 1;
}

int TakeTwenty(int a) { return a + 20; }

constexpr const char* kPairInAPlace =
    "    import \"DPI-C\" context function int call_place(input int a);\n"
    "    function int place_f(input int a); return a * 3; endfunction\n"
    "    export \"DPI-C\" function place_f;\n";

constexpr const char* kPlainImport =
    "  import \"DPI-C\" function int take(input int a);\n";

uint64_t PlaceResult(const std::string& src, const char* variable) {
  SimFixture f;
  RunDesignWithC(src, f,
                 {{"call_place", CAddress(&CallPlaceExport)},
                  {"take", CAddress(&TakeTwenty)}},
                 "annex_h_09_02_place");
  return DesignValue(f, variable);
}

std::string WithPair(const std::string& before, const std::string& after) {
  std::string src = before;
  src += kPairInAPlace;
  src += after;
  return src;
}

std::string WithImport(const std::string& before, const std::string& after) {
  std::string src = before;
  src += kPlainImport;
  src += after;
  return src;
}

TEST(PairDeclaredInAScope, AModulesPairIsCalledBothWays) {
  EXPECT_EQ(PlaceResult(WithPair("module t;\n",
                                 "  int r;\n"
                                 "  initial r = call_place(5);\n"
                                 "endmodule\n"),
                        "r"),
            16u);
}

TEST(PairDeclaredInAScope, AProgramsPairIsCalledBothWays) {
  EXPECT_EQ(PlaceResult(WithPair("program p;\n",
                                 "  int r;\n"
                                 "  initial r = call_place(5);\n"
                                 "endprogram\n"
                                 "module t;\n"
                                 "  p u();\n"
                                 "endmodule\n"),
                        "u.r"),
            16u);
}

TEST(PairDeclaredInAScope, AnInterfacesPairIsCalledBothWays) {
  EXPECT_EQ(PlaceResult(WithPair("interface i;\n",
                                 "  int r;\n"
                                 "  initial r = call_place(5);\n"
                                 "endinterface\n"
                                 "module t;\n"
                                 "  i u();\n"
                                 "endmodule\n"),
                        "u.r"),
            16u);
}

TEST(PairDeclaredInAScope, APackagesPairIsCalledBothWays) {
  EXPECT_EQ(PlaceResult(WithPair("package pk;\n",
                                 "endpackage\n"
                                 "module t;\n"
                                 "  int r;\n"
                                 "  initial r = pk::call_place(5);\n"
                                 "endmodule\n"),
                        "r"),
            16u);
}

TEST(PairDeclaredInAScope, TheCompilationUnitsPairIsCalledBothWays) {
  EXPECT_EQ(PlaceResult(WithPair("",
                                 "module t;\n"
                                 "  int r;\n"
                                 "  initial r = call_place(5);\n"
                                 "endmodule\n"),
                        "r"),
            16u);
}

TEST(PairDeclaredInAScope, AConditionalGenerateBlocksPairIsCalledBothWays) {
  EXPECT_EQ(PlaceResult(WithPair("module t;\n"
                                 "  int r;\n"
                                 "  if (1) begin : g\n",
                                 "    initial r = call_place(5);\n"
                                 "  end\n"
                                 "endmodule\n"),
                        "r"),
            16u);
}

TEST(PairDeclaredInAScope, ALoopGenerateBlocksPairIsCalledBothWays) {
  EXPECT_EQ(PlaceResult(WithPair("module t;\n"
                                 "  int r;\n"
                                 "  for (genvar i = 0; i < 1; i++) begin : g\n",
                                 "    initial r = call_place(5);\n"
                                 "  end\n"
                                 "endmodule\n"),
                        "r"),
            16u);
}

TEST(PairDeclaredInAScope, ACaseGenerateBlocksPairIsCalledBothWays) {
  EXPECT_EQ(PlaceResult(WithPair("module t;\n"
                                 "  int r;\n"
                                 "  case (1)\n"
                                 "    1: begin : g\n",
                                 "    initial r = call_place(5);\n"
                                 "    end\n"
                                 "  endcase\n"
                                 "endmodule\n"),
                        "r"),
            16u);
}

TEST(ImportDeclaredInAScope, AnInterfacesImportIsCalled) {
  EXPECT_EQ(PlaceResult(WithImport("interface i;\n",
                                   "  int r;\n"
                                   "  initial r = take(5);\n"
                                   "endinterface\n"
                                   "module t;\n"
                                   "  i u();\n"
                                   "endmodule\n"),
                        "u.r"),
            25u);
}

TEST(ImportDeclaredInAScope, APackagesImportIsCalled) {
  EXPECT_EQ(PlaceResult(WithImport("package pk;\n",
                                   "endpackage\n"
                                   "module t;\n"
                                   "  int r;\n"
                                   "  initial r = pk::take(5);\n"
                                   "endmodule\n"),
                        "r"),
            25u);
}

TEST(ImportDeclaredInAScope, TheCompilationUnitsImportIsCalled) {
  EXPECT_EQ(PlaceResult(WithImport("",
                                   "module t;\n"
                                   "  int r;\n"
                                   "  initial r = take(5);\n"
                                   "endmodule\n"),
                        "r"),
            25u);
}

TEST(ImportDeclaredInAScope, EachLoopGenerateBlocksImportIsCalled) {
  SimFixture f;
  RunDesignWithC(
      "module t;\n"
      "  int a, b;\n"
      "  for (genvar i = 0; i < 2; i++) begin : g\n"
      "    import \"DPI-C\" function int take(input int a);\n"
      "    if (i == 0) initial a = take(5);\n"
      "    else initial b = take(6);\n"
      "  end\n"
      "endmodule\n",
      f, {{"take", CAddress(&TakeTwenty)}}, "annex_h_09_02_loop_import");
  EXPECT_EQ(DesignValue(f, "a"), 25u);
  EXPECT_EQ(DesignValue(f, "b"), 26u);
}

int CallFunctionExport(const char* name) {
  auto g = NamedExport<int (*)()>(name);
  return g == nullptr ? -1 : g();
}

int CallTaskExport(const char* name) {
  auto g = NamedExport<int (*)(int*)>(name);
  int seen = -1;
  if (g != nullptr) g(&seen);
  SeeInC({seen});
  return 0;
}

int CallG() { return CallFunctionExport("inst_g"); }

int CallGTask() { return CallTaskExport("inst_g_task"); }

int CallOwnG() { return CallFunctionExport("own_g"); }

int CallOwnTask() { return CallTaskExport("own_task"); }

TEST(TransitiveContext, AnImportCallingTheExportMatchesANativeCaller) {
  SimFixture f;
  RunDesignWithC(
      "module m #(int ID);\n"
      "  int v = ID;\n"
      "  function int inst_g(); return v; endfunction\n"
      "  export \"DPI-C\" function inst_g;\n"
      "  import \"DPI-C\" context function int f_prime();\n"
      "  function int f(); return inst_g(); endfunction\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = f();\n"
      "    b = f_prime();\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  m #(40) u1();\n"
      "  m #(80) u2();\n"
      "endmodule\n",
      f, {{"f_prime", CAddress(&CallG)}}, "annex_h_09_02_transitive");
  EXPECT_EQ(DesignValue(f, "u1.a"), 40u);
  EXPECT_EQ(DesignValue(f, "u1.b"), 40u);
  EXPECT_EQ(DesignValue(f, "u2.a"), 80u);
  EXPECT_EQ(DesignValue(f, "u2.b"), 80u);
}

TEST(TransitiveContext, AnImportCalledFromAnotherInstanceKeepsItsOwn) {
  SimFixture f;
  RunDesignWithC(
      "module m #(int ID);\n"
      "  int v = ID;\n"
      "  function int inst_g(); return v; endfunction\n"
      "  export \"DPI-C\" function inst_g;\n"
      "  import \"DPI-C\" context function int f_prime();\n"
      "endmodule\n"
      "module t;\n"
      "  m #(40) u1();\n"
      "  m #(80) u2();\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    #1 a = u1.f_prime();\n"
      "    b = u2.f_prime();\n"
      "  end\n"
      "endmodule\n",
      f, {{"f_prime", CAddress(&CallG)}}, "annex_h_09_02_called_elsewhere");
  EXPECT_EQ(DesignValue(f, "a"), 40u);
  EXPECT_EQ(DesignValue(f, "b"), 80u);
}

TEST(TransitiveContext, AnImportedTaskEnablesTheExportOfItsInstance) {
  SimFixture f;
  RunDesignWithC(
      "module m #(int ID);\n"
      "  int v = ID;\n"
      "  task inst_g_task(output int o); o = v; endtask\n"
      "  export \"DPI-C\" task inst_g_task;\n"
      "  import \"DPI-C\" context task f_prime();\n"
      "  initial #ID f_prime();\n"
      "endmodule\n"
      "module t;\n"
      "  m #(40) u1();\n"
      "  m #(80) u2();\n"
      "endmodule\n",
      f, {{"f_prime", CAddress(&CallGTask)}}, "annex_h_09_02_task");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{40, 80}));
}

TEST(TransitiveContext, AModulesExportIsNotItsGenerateBlocksNamesake) {
  SimFixture f;
  RunDesignWithC(
      "module t;\n"
      "  function int own_g(); return 40; endfunction\n"
      "  task own_task(output int o); #1 o = 41; endtask\n"
      "  export \"DPI-C\" function own_g;\n"
      "  export \"DPI-C\" task own_task;\n"
      "  import \"DPI-C\" context function int f_prime();\n"
      "  import \"DPI-C\" context task f_task();\n"
      "  int a;\n"
      "  if (1) begin : g\n"
      "    function int own_g(); return 80; endfunction\n"
      "    task own_task(output int o); o = 81; endtask\n"
      "    initial begin a = f_prime(); f_task(); end\n"
      "  end\n"
      "endmodule\n",
      f, {{"f_prime", CAddress(&CallOwnG)}, {"f_task", CAddress(&CallOwnTask)}},
      "annex_h_09_02_namesake");
  EXPECT_EQ(DesignValue(f, "a"), 40u);
  EXPECT_EQ(SeenInC(), (std::vector<long long>{41}));
}

int CallTopG() {
  SeeInC({CallFunctionExport("top_g")});
  return 0;
}

TEST(TransitiveContext, EachTopModuleCallsItsOwnExport) {
  constexpr const char* kPair =
      "  function int top_g(); return v; endfunction\n"
      "  export \"DPI-C\" function top_g;\n"
      "  import \"DPI-C\" context function int f_prime();\n"
      "  int a;\n";
  SimFixture f;
  SeenInC().clear();
  RunDesignWithImportsBound(
      ElaborateSrcAllTops(std::string("module p;\n  int v = 40;\n") + kPair +
                              "  initial a = f_prime();\nendmodule\n"
                              "module q;\n  int v = 80;\n" +
                              kPair +
                              "  initial #1 a = f_prime();\nendmodule\n",
                          f),
      f, {{"f_prime", CAddress(&CallTopG)}}, "annex_h_09_02_tops");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(SeenInC(), (std::vector<long long>{40, 80}));
}

TEST(TransitiveContext, EachLoopGenerateBlockCallsItsOwnExport) {
  SimFixture f;
  RunDesignWithC(
      "module m #(int ID);\n"
      "  int a[2];\n"
      "  for (genvar i = 0; i < 2; i++) begin : g\n"
      "    function int inst_g(); return ID + i; endfunction\n"
      "    export \"DPI-C\" function inst_g;\n"
      "    import \"DPI-C\" context function int f_prime();\n"
      "    initial a[i] = f_prime();\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  int u, v, w, x;\n"
      "  m #(40) u1();\n"
      "  m #(80) u2();\n"
      "  initial #1 begin\n"
      "    u = u1.a[0]; v = u1.a[1]; w = u2.a[0]; x = u2.a[1];\n"
      "  end\n"
      "endmodule\n",
      f, {{"f_prime", CAddress(&CallG)}}, "annex_h_09_02_loop_export");
  EXPECT_EQ(DesignValue(f, "u"), 40u);
  EXPECT_EQ(DesignValue(f, "v"), 41u);
  EXPECT_EQ(DesignValue(f, "w"), 80u);
  EXPECT_EQ(DesignValue(f, "x"), 81u);
}

TEST(TransitiveContext, AnExportReenteredThroughAnImportKeepsItsInstance) {
  SimFixture f;
  RunDesignWithC(
      "module m #(int ID);\n"
      "  int v = ID;\n"
      "  int depth;\n"
      "  import \"DPI-C\" context function int f_prime();\n"
      "  function int inst_g();\n"
      "    depth++;\n"
      "    return depth < 3 ? f_prime() : v;\n"
      "  endfunction\n"
      "  export \"DPI-C\" function inst_g;\n"
      "  int b;\n"
      "  initial b = f_prime();\n"
      "endmodule\n"
      "module t;\n"
      "  m #(40) u1();\n"
      "  m #(80) u2();\n"
      "endmodule\n",
      f, {{"f_prime", CAddress(&CallG)}}, "annex_h_09_02_reentered");
  EXPECT_EQ(DesignValue(f, "u1.b"), 40u);
  EXPECT_EQ(DesignValue(f, "u2.b"), 80u);
}

int FillFromInstance() {
  auto fill = NamedExport<void (*)(int*)>("inst_fill");
  int seen = -1;
  if (fill != nullptr) fill(&seen);
  return seen;
}

TEST(TransitiveContext, AnExportedFunctionOfAnInstanceFillsItsOutput) {
  SimFixture f;
  RunDesignWithC(
      "module m #(int ID);\n"
      "  int v = ID;\n"
      "  function void inst_fill(output int o); o = v; endfunction\n"
      "  export \"DPI-C\" function inst_fill;\n"
      "  import \"DPI-C\" context function int f_prime();\n"
      "  int b;\n"
      "  initial b = f_prime();\n"
      "endmodule\n"
      "module t;\n"
      "  m #(40) u1();\n"
      "  m #(80) u2();\n"
      "endmodule\n",
      f, {{"f_prime", CAddress(&FillFromInstance)}}, "annex_h_09_02_fill");
  EXPECT_EQ(DesignValue(f, "u1.b"), 40u);
  EXPECT_EQ(DesignValue(f, "u2.b"), 80u);
}

}  // namespace
