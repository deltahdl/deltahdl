#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "elaborator/elaborator.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "lexer/lexer.h"
#include "parser/ast_design.h"
#include "parser/parser.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(TopLevelModules, TopLevelModuleSimulates) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module top;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd42;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 42u);
}

TEST(TopLevelModules, ASourceWithoutAModuleIsReportedWhenItIsRun) {
  for (const char* src :
       {"typedef int word_t;\n", "package p; int x = 3; endpackage\n",
        "class C; int x; endclass\n", "interface i; endinterface\n",
        "checker c; endchecker\n",
        "function int f(); return 1; endfunction\nint u = f();\n",
        ("primitive u(output o, input a);\n"
         "  table 0 : 1; 1 : 0; endtable\n"
         "endprimitive\n")}) {
    SimFixture f;
    auto* design = ElaborateSrcAllTops(src, f);
    ASSERT_NE(design, nullptr) << src;
    LowerAndRun(design, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "design contains no top-level module", 0,
                              "23.3.1"))
        << src;
    EXPECT_EQ(f.diag.ErrorCount(), 1U) << src;
  }
}

TEST(TopLevelModules, ATopLevelProgramIsNoTopLevelModule) {
  const std::string kProgram =
      "program p; initial $display(\"p\"); endprogram\n";
  for (const char* rest :
       {"", "interface i; endinterface\npackage k; endpackage\n",
        "module a; b u(); endmodule\nmodule b; a u(); endmodule\n"}) {
    SimFixture f;
    EXPECT_EQ(RunCaptureAllTops(rest + kProgram, f), "") << rest;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "design contains no top-level module", 0,
                              "23.3.1"))
        << rest;
    EXPECT_EQ(f.diag.ErrorCount(), 1U) << rest;
  }
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops("module m; endmodule\n" + kProgram, f), "p\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

const char* const kOneOfEach =
    "module m; endmodule\n"
    "program p; endprogram\n"
    "interface i; endinterface\n"
    "checker c; endchecker\n"
    "config onlyp; design p; endconfig\n"
    "config both; design p m; endconfig\n";

CompilationUnit* ParseOneOfEach(SimFixture& f) {
  auto fid = f.mgr.AddFile("<test>", kOneOfEach);
  Lexer lexer(f.mgr.FileContent(fid), fid, f.diag);
  return Parser(lexer, f.arena, f.diag).Parse();
}

TEST(TopLevelModules, TheTopsNamedForARunHoldAtLeastOneModule) {
  const auto kRun = [](SimFixture& f,
                       const std::vector<std::string_view>& tops) {
    auto* design =
        Elaborator(f.arena, f.diag, ParseOneOfEach(f)).Elaborate(tops);
    ASSERT_NE(design, nullptr);
    LowerAndRun(design, f);
  };
  for (const char* top : {"p", "i", "c"}) {
    SimFixture f;
    kRun(f, {top});
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "design contains no top-level module", 0,
                              "23.3.1"))
        << top;
  }
  SimFixture f;
  kRun(f, {"p", "m"});
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TopLevelModules, AConfigurationsDesignHoldsAtLeastOneModule) {
  for (const bool kHoldsAModule : {false, true}) {
    SimFixture f;
    CompilationUnit* unit = ParseOneOfEach(f);
    auto* design = Elaborator(f.arena, f.diag, unit)
                       .Elaborate(unit->configs[kHoldsAModule]);
    ASSERT_NE(design, nullptr) << kHoldsAModule;
    LowerAndRun(design, f);
    EXPECT_EQ(ReportedError(f.diag.Diagnostics(),
                            "design contains no top-level module", 0, "23.3.1"),
              !kHoldsAModule);
    EXPECT_EQ(f.diag.HasErrors(), !kHoldsAModule);
  }
}

TEST(TopLevelModules, DollarRootAssignSimulates) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module top;\n"
      "  logic [7:0] a;\n"
      "  initial $root.top.a = 8'd99;\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 99u);
}

TEST(TopLevelModules, DollarRootReadSimulates) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module top;\n"
      "  logic [7:0] src, dst;\n"
      "  initial begin\n"
      "    src = 8'd77;\n"
      "    dst = $root.top.src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 77u);
}

TEST(TopLevelModules, DollarRootDisambiguatesFromLocalScope) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module child;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd10;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] x;\n"
      "  child child_inst();\n"
      "  initial begin\n"
      "    x = 8'd20;\n"
      "    x = $root.top.x;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 20u);
}

TEST(TopLevelModulesAndRoot, RootedPathReachesTheTopLevelInstanceNotTheLocal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module B;\n"
                 "  int v;\n"
                 "endmodule\n"
                 "module A;\n"
                 "  B B();\n"
                 "  initial #1 $display(\"local %0d rooted %0d full %0d\",\n"
                 "      B.v, $root.A_top.B.v, $root.A_top.A.B.v);\n"
                 "endmodule\n"
                 "module A_top;\n"
                 "  A A();\n"
                 "  B B();\n"
                 "  initial begin A.B.v = 2; B.v = 3; end\n"
                 "endmodule\n",
                 f),
      "local 2 rooted 3 full 2\n");
}

TEST(TopLevelModulesAndRoot, RootedPathWritesAndNetsReachTheTopLevelInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module B #(parameter int P = 0);\n"
                       "  int v;\n"
                       "  wire [7:0] w = P;\n"
                       "endmodule\n"
                       "module A;\n"
                       "  B #(.P(5)) B();\n"
                       "  initial begin\n"
                       "    #1 $root.A_top.B.v = 7;\n"
                       "    B.v = 4;\n"
                       "    #1 $display(\"%0d %0d\", B.w, $root.A_top.B.w);\n"
                       "  end\n"
                       "endmodule\n"
                       "module A_top;\n"
                       "  A A();\n"
                       "  B #(.P(9)) B();\n"
                       "  initial #3 $display(\"%0d %0d\", B.v, A.B.v);\n"
                       "endmodule\n",
                       f),
            "5 9\n7 4\n");
}

TEST(TopLevelModulesAndRoot, ParallelTopsKeepTheirOwnDeclarations) {
  SimFixture f;
  auto* design = ElaborateSrcAllTops(
      "module t1;\n"
      "  int x = 1, r1, r2;\n"
      "  initial #1 begin r1 = x; r2 = t2.x; end\n"
      "endmodule\n"
      "module t2;\n"
      "  int x = 2, r1, r2, r3;\n"
      "  initial #1 begin r1 = x; r2 = t1.x; r3 = $root.t2.x; end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"x", 1u},
                    {"r1", 1u},
                    {"r2", 2u},
                    {"t2.x", 2u},
                    {"t2.r1", 2u},
                    {"t2.r2", 1u},
                    {"t2.r3", 2u}});
}

TEST(RootedNameRun, AnUnrootedNameThatCouldBeLocalIsLocal) {
  SimFixture f;
  EXPECT_EQ(
      RunCaptureAllTops("module X;\n  logic [3:0] v = 4'd1;\nendmodule\n"
                        "module leaf;\n  logic [3:0] v = 4'd2;\nendmodule\n"
                        "module t;\n  leaf X();\n"
                        "  initial #1 $display(\"%0d %0d\", X.v, $root.X.v);\n"
                        "endmodule\n",
                        f),
      "2 1\n");
}

TEST(RootedNameRun, ARootedNameRunsThroughInstancesAndNamedBlocks) {
  SimFixture f;
  EXPECT_EQ(
      RunCaptureAllTops("module amod;\n"
                        "  initial begin : keep\n    static logic hold = 1;\n"
                        "  end\nendmodule\n"
                        "module wave;\n  amod a();\n"
                        "  initial begin : wave1\n    begin : innerwave\n"
                        "      static logic hold = 0;\n    end\n  end\n"
                        "endmodule\n"
                        "module t;\n"
                        "  initial #1 $display(\"%b %b\", "
                        "$root.wave.a.keep.hold, "
                        "$root.wave.wave1.innerwave.hold);\n"
                        "endmodule\n",
                        f),
      "1 0\n");
}

}  // namespace
