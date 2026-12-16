#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(DefparamSimulation, OverriddenParameterVisibleAtRuntime) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter int VAL = 1) ();\n"
      "  int observed;\n"
      "  initial observed = VAL;\n"
      "endmodule\n"
      "module top;\n"
      "  child u();\n"
      "  defparam u.VAL = 42;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* var = f.ctx.FindVariable("u.observed");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(DefparamSimulation, LastDefparamVisibleAtRuntime) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter int VAL = 1) ();\n"
      "  int observed;\n"
      "  initial observed = VAL;\n"
      "endmodule\n"
      "module top;\n"
      "  child u();\n"
      "  defparam u.VAL = 10;\n"
      "  defparam u.VAL = 20;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* var = f.ctx.FindVariable("u.observed");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 20u);
}

TEST(DefparamSimulation, OverriddenStringParameterVisibleAtRuntime) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  parameter string P = \"abc\";\n"
      "endmodule\n"
      "module top;\n"
      "  child u();\n"
      "  defparam u.P = \"xyz\";\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* var = f.ctx.FindVariable("u.P");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(Logic4VecToString(var->value), "xyz");
}

TEST(DefparamSimulation, OverriddenStringParameterLongerThanEightCharacters) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  parameter string P = \"abc\";\n"
      "endmodule\n"
      "module top;\n"
      "  child u();\n"
      "  defparam u.P = \"John Smith\";\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* var = f.ctx.FindVariable("u.P");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(Logic4VecToString(var->value), "John Smith");
}

TEST(DefparamSimulation, ADefparamNamingAnotherParameterKeepsEveryCharacter) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  parameter string P = \"abc\";\n"
      "endmodule\n"
      "module top;\n"
      "  parameter string WANTED = \"John Smith\";\n"
      "  child u();\n"
      "  defparam u.P = WANTED;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* var = f.ctx.FindVariable("u.P");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(Logic4VecToString(var->value), "John Smith");
}

TEST(DefparamSimulation, RealRightHandSideTakesTheParametersTypeOrItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m1;\n"
                       "  real r1, r2;\n"
                       "  parameter [2:0] A = 3'h2;\n"
                       "  parameter B = 3'h2;\n"
                       "  initial begin\n"
                       "    r1 = A; r2 = B;\n"
                       "    $display(\"r1 is %f r2 is %f\", r1, r2);\n"
                       "  end\n"
                       "endmodule\n"
                       "module m2;\n"
                       "  defparam f1.A = 3.1415;\n"
                       "  defparam f1.B = 3.1415;\n"
                       "  m1 f1();\n"
                       "endmodule\n",
                       f),
            "r1 is 3.000000 r2 is 3.141500\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, AnInstanceSelectReachesThatElementAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  parameter P = 1;\n"
                       "endmodule\n"
                       "module cel;\n"
                       "  child c();\n"
                       "endmodule\n"
                       "module top;\n"
                       "  cel u[0:1]();\n"
                       "  cel w[0:1]();\n"
                       "  defparam u[1].c.P = 5;\n"
                       "  defparam w[0].c.P = 7;\n"
                       "  initial #1 $display(\"%0d %0d %0d %0d\", u[0].c.P, "
                       "u[1].c.P, w[0].c.P, w[1].c.P);\n"
                       "endmodule\n",
                       f),
            "1 5 7 1\n");
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(DefparamSimulation, ANamedBlocksParameterTakesTheDefparamInItsInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  initial begin : blk\n"
                       "    parameter Q = 3;\n"
                       "    #1 $display(\"%m %0d\", Q);\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  defparam u.blk.Q = 6;\n"
                       "  child u();\n"
                       "  child v();\n"
                       "endmodule\n",
                       f),
            "top.u.blk 6\ntop.v.blk 3\n");
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(DefparamSimulation, SubroutineAndNestedBlockParametersTakeDefparams) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  task t;\n"
                       "    begin : blk\n"
                       "      parameter Q = 3;\n"
                       "      $display(\"t %0d\", Q);\n"
                       "    end\n"
                       "  endtask\n"
                       "  function int f;\n"
                       "    begin : fb\n"
                       "      parameter R = 4;\n"
                       "      return R;\n"
                       "    end\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    begin : a\n"
                       "      begin : b\n"
                       "        parameter S = 5;\n"
                       "        $display(\"ab %0d\", S);\n"
                       "      end\n"
                       "    end\n"
                       "    t;\n"
                       "    $display(\"f %0d\", f());\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  defparam u.t.blk.Q = 6;\n"
                       "  defparam u.f.fb.R = 7;\n"
                       "  defparam top.u.a.b.S = 8;\n"
                       "  child u();\n"
                       "endmodule\n",
                       f),
            "ab 8\nt 6\nf 7\n");
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(DefparamSimulation, BlockParameterDefparamsFoldReplaceAndReachTasks) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  task t;\n"
                       "    parameter R = 1;\n"
                       "    $display(\"t %0d\", R);\n"
                       "  endtask\n"
                       "  initial begin : blk\n"
                       "    parameter Q = 3;\n"
                       "    $display(\"blk %0d\", Q);\n"
                       "    t;\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  parameter W = 4;\n"
                       "  defparam u.blk.Q = 6;\n"
                       "  defparam u.blk.Q = W + 1;\n"
                       "  defparam u.t.R = 2;\n"
                       "  child u();\n"
                       "endmodule\n",
                       f),
            "blk 5\nt 2\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, AnElementsGenerateLoopFollowsItsOwnDefparam) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  parameter P = 1;\n"
                       "endmodule\n"
                       "module cel;\n"
                       "  parameter N = 1;\n"
                       "  leaf k[0:1]();\n"
                       "  for (genvar i = 0; i < N; i++) begin : g\n"
                       "    leaf c();\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  cel u[0:1]();\n"
                       "  defparam u[1].N = 2;\n"
                       "  initial #1 $display(\"%0d %0d %0d %0d\", u[0].N, "
                       "u[1].N, u[1].g[1].c.P, u[1].k[1].P);\n"
                       "endmodule\n",
                       f),
            "1 2 1 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, RealStringAndForkBlockParametersTakeDefparams) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  initial begin : blk\n"
                       "    int v;\n"
                       "    parameter A = 1;\n"
                       "    parameter real R = 1.5;\n"
                       "    parameter string S = \"ab\";\n"
                       "    L: v = 0;\n"
                       "    fork : fk\n"
                       "      parameter F = 2;\n"
                       "      $display(\"%0d %0d %0.2f %s\", A, F, R, S);\n"
                       "    join\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  defparam u.blk.R = 2.25;\n"
                       "  defparam u.blk.S = \"hello\";\n"
                       "  defparam u.blk.fk.F = 9;\n"
                       "  child u();\n"
                       "endmodule\n",
                       f),
            "1 9 2.25 hello\n");
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(DefparamSimulation, ADefparamPicksTheGenerateBlockItNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  parameter P = 1;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  if (1) begin : g1\n"
                       "    child u();\n"
                       "  end\n"
                       "  if (1) begin : g2\n"
                       "    child u();\n"
                       "  end\n"
                       "  defparam g2.u.P = 5;\n"
                       "  initial #1 $display(\"%0d %0d\", g1.u.P, g2.u.P);\n"
                       "endmodule\n",
                       f),
            "1 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, AnIsolatedElementKeepsItsGenerateBlocksDefparam) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  parameter P = 1;\n"
                       "endmodule\n"
                       "module cel;\n"
                       "  if (1) begin : g\n"
                       "    leaf k();\n"
                       "    defparam k.P = 4;\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  cel u[0:1]();\n"
                       "  initial #1 $display(\"%0d %0d\", u[0].g.k.P, "
                       "u[1].g.k.P);\n"
                       "endmodule\n",
                       f),
            "4 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, ADefparamResizesADeclarationItsParameterSizes) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module mm #(DWIDTH = 8)();\n"
          "  logic [DWIDTH-1:0] data;\n"
          "  wire [DWIDTH-1:0] w;\n"
          "  initial begin data = '1; #1 $display(\"%h\", data); end\n"
          "endmodule\n"
          "module top;\n"
          "  mm d();\n"
          "  defparam d.DWIDTH = 12;\n"
          "  initial #2 $display(\"%0d %0d %0d\", d.DWIDTH, $bits(d.data),\n"
          "                       $bits(d.w));\n"
          "endmodule\n",
          f),
      "fff\n12 12 12\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, ADefparamResizesAnInterfacesDeclaration) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface ifc #(DWIDTH = 8);\n"
          "  logic [DWIDTH-1:0] data;\n"
          "endinterface\n"
          "module top;\n"
          "  ifc d();\n"
          "  defparam d.DWIDTH = 12;\n"
          "  initial begin d.data = '1; #1 $display(\"%h\", d.data); end\n"
          "endmodule\n",
          f),
      "fff\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, ADefparamResizesGenerateBlockDeclarations) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module mm #(W = 4)();\n"
                 "  for (genvar i = 1; i < 3; i++) begin : g\n"
                 "    logic [W*i-1:0] v;\n"
                 "  end\n"
                 "  if (1) begin : b\n"
                 "    wire [W-1:0] n;\n"
                 "  end\n"
                 "  wire s;\n"
                 "endmodule\n"
                 "module top;\n"
                 "  mm d();\n"
                 "  defparam d.W = 5;\n"
                 "  initial #1 $display(\"%0d %0d %0d %0d\", $bits(d.g[1].v),\n"
                 "                      $bits(d.g[2].v), $bits(d.s),\n"
                 "                      $bits(d.b.n));\n"
                 "endmodule\n",
                 f),
      "5 10 1 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, ADefparamResizesAnUnpackedDimension) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module mm #(N = 2)();\n"
                "  logic [3:0] x[N];\n"
                "  logic [3:0] y[N:1];\n"
                "  logic z[2][N];\n"
                "  initial begin\n"
                "    foreach (x[i]) x[i] = i;\n"
                "    #1 $display(\"%0d %0d %0d %0d %0d %0d\", $size(x), x[3],\n"
                "                $size(y), $left(y), $right(y), $size(z, 2));\n"
                "  end\n"
                "endmodule\n"
                "module top;\n"
                "  mm d();\n"
                "  defparam d.N = 4;\n"
                "endmodule\n",
                f),
            "4 3 4 4 1 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, AProgramInstancesParameterTakesADefparam) {
  SimFixture f;
  EXPECT_EQ(RunCapture("program pr #(parameter int P = 1);\n"
                       "  initial $display(\"P %0d\", P);\n"
                       "endprogram\n"
                       "module top;\n"
                       "  pr u();\n"
                       "  defparam u.P = 5;\n"
                       "endmodule\n",
                       f),
            "P 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, TheLaterOfTwoAssignmentsInOneStatementWins) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child #(parameter int A = 1) ();\n"
                       "  initial $display(\"A %0d\", A);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  child u();\n"
                       "  defparam u.A = 3, u.A = 4;\n"
                       "endmodule\n",
                       f),
            "A 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, TheDefparamLaterInTheSourceWinsAcrossModules) {
  const char* const kChild =
      "module child #(parameter int A = 1) ();\n"
      "  initial $display(\"A %0d\", A);\n"
      "endmodule\n";
  const char* const kTop =
      "module top;\n  child u();\n  defparam u.A = 3;\nendmodule\n";
  const char* const kAnnotate =
      "module annotate;\n  defparam top.u.A = 4;\nendmodule\n";
  struct Order {
    std::string src;
    const char* printed;
  };
  const Order kOrders[] = {
      {std::string(kChild) + kTop + kAnnotate, "A 4\n"},
      {std::string(kChild) + kAnnotate + kTop, "A 3\n"},
  };
  for (const Order& order : kOrders) {
    SCOPED_TRACE(order.src);
    SimFixture f;
    EXPECT_EQ(RunCaptureAllTops(order.src, f), order.printed);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(DefparamSimulation,
     DISABLED_StringAndHandleTargetsTakeAPartOfAnAggregate) {
  const char* const kParams =
      "parameter ps_t P = '{s: \"hi\"};\n"
      "parameter K KA [2] = '{null, null};\n";
  const char* const kAssigns =
      "defparam u.T = P.s, u.C = P.s[0], u.H = KA[0];\n";
  const std::string kPlaces[] = {
      std::string("  ") + kParams + "  kid u();\n  " + kAssigns,
      std::string("  ") + kParams + "  if (1) begin : g\n    kid u();\n    " +
          kAssigns + "  end\n",
      std::string("  if (1) begin : g\n    ") + kParams + "    kid u();\n    " +
          kAssigns + "  end\n",
  };
  for (const std::string& place : kPlaces) {
    SCOPED_TRACE(place);
    SimFixture f;
    EXPECT_EQ(
        RunCapture("class K;\nendclass\n"
                   "typedef struct { string s; } ps_t;\n"
                   "module kid;\n"
                   "  parameter string T = \"x\";\n"
                   "  parameter int C = 0;\n"
                   "  parameter K H = null;\n"
                   "  initial $display(\"%s %0d %0d\", T, C, H == null);\n"
                   "endmodule\n"
                   "module top;\n" +
                       place + "endmodule\n",
                   f),
        "hi 104 1\n");
    EXPECT_TRUE(f.diag.Diagnostics().empty());
  }
}

TEST(DefparamSimulation, ABlockParameterTakesAConstantExpression) {
  struct Rhs {
    const char* value;
    const char* printed;
  };
  const Rhs kValues[] = {{"1.5 + 1", "Q 2.50\n"}, {"2 + 3", "Q 5.00\n"}};
  for (const Rhs& rhs : kValues) {
    SCOPED_TRACE(rhs.value);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string("module c;\n"
                                     "  initial begin : blk\n"
                                     "    parameter real Q = 3.0;\n"
                                     "    $display(\"Q %0.2f\", Q);\n"
                                     "  end\n"
                                     "endmodule\n"
                                     "module top;\n"
                                     "  defparam u.blk.Q = ") +
                             rhs.value + ";\n  c u();\nendmodule\n",
                         f),
              rhs.printed);
    EXPECT_TRUE(f.diag.Diagnostics().empty());
  }
}

TEST(DefparamSimulation, TheAnnotateExampleSizesEachInstancesPorts) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "module top;\n"
                "  logic clk = 0;\n"
                "  logic [0:4] in1 = 5'b10110;\n"
                "  logic [0:9] in2 = 10'b1101100101;\n"
                "  wire [0:4] o1;\n"
                "  wire [0:9] o2;\n"
                "  vdff m1 (o1, in1, clk);\n"
                "  vdff m2 (o2, in2, clk);\n"
                "  initial begin\n"
                "    #1 clk = 1;\n"
                "    #30 $display(\"%b %b\", o1, o2);\n"
                "    $display(\"%0d %0d\", $bits(m1.in), $bits(m2.in));\n"
                "  end\n"
                "endmodule\n"
                "module vdff (out, in, clk);\n"
                "  parameter size = 1, delay = 1;\n"
                "  input [0:size-1] in;\n"
                "  input clk;\n"
                "  output [0:size-1] out;\n"
                "  logic [0:size-1] out;\n"
                "  always @(posedge clk)\n"
                "    # delay out = in;\n"
                "endmodule\n"
                "module annotate;\n"
                "  defparam\n"
                "    top.m1.size = 5,\n"
                "    top.m1.delay = 10,\n"
                "    top.m2.size = 10,\n"
                "    top.m2.delay = 20;\n"
                "endmodule\n",
                f),
            "10110 1101100101\n5 10\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DefparamSimulation, AnInstanceKeepsTheTypesItsOwnNamesStandFor) {
  struct Design {
    std::string_view module;
    std::string_view first;
    std::string_view second;
    std::string_view printed;
  };
  for (const Design& each :
       {Design{"module d #(parameter type T = int, parameter N = 4)\n"
               "    (output T p, output [N-1:0] q);\n  T v;\n",
               "d #(.T(logic [6:0]))", "d #(.T(logic [4:0]))",
               "7 7 8\n5 5 4\n"},
        Design{"module d #(parameter type T = int, parameter N = 4) (p, q);\n"
               "  typedef struct packed {T a; logic b;} s;\n"
               "  output s p;\n  output [N-1:0] q;\n  s v;\n",
               "d #(.T(logic [6:0]))", "d #(.T(logic [4:0]))",
               "8 8 8\n6 6 4\n"},
        Design{"module d(p, q);\n"
               "  parameter type T = int;\n  parameter N = 4;\n"
               "  output T p;\n  output [N-1:0] q;\n  T v;\n",
               "d #(.T(a2))", "d #(.T(a3))", "2 2 8\n3 3 4\n"},
        Design{"module e(p, q);\n"
               "  typedef logic s [3];\n  output s p;\n  output [3:0] q;\n"
               "  s v;\n  initial #2 $display(\"%0d %0d %0d\",\n"
               "                           $bits(p), $bits(v), $bits(q));\n"
               "endmodule\n"
               "module d(p, q);\n"
               "  typedef logic s [2];\n  parameter N = 4;\n"
               "  output s p;\n  output [N-1:0] q;\n  s v;\n",
               "d", "e", "2 2 8\n3 3 4\n"}}) {
    const std::string kSrc =
        "typedef logic a2 [2];\ntypedef logic a3 [3];\n" +
        std::string(each.module) +
        "  initial #1 $display(\"%0d %0d %0d\",\n"
        "                                   $bits(p), $bits(v), $bits(q));\n"
        "endmodule\nmodule t;\n  " +
        std::string(each.first) + " u();\n  " + std::string(each.second) +
        " w();\n  defparam u.N = 8;\nendmodule\n";
    SCOPED_TRACE(kSrc);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), each.printed);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(DefparamSimulation, AStructureOfATypeParameterKeepsItsInstancesSize) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module d #(parameter type T = int, parameter N = 4) ();\n"
                 "  typedef struct packed {T a; logic b;} s;\n"
                 "  typedef T t2;\n  typedef T [1:0] t3;\n"
                 "  s v = '1;\n  wire s w;\n  localparam s P = '1;\n"
                 "  t2 x;\n  t3 y;\n"
                 "  initial #1 $display(\"%b %0d %b %0d %0d %0d\", v,\n"
                 "                      $bits(w), P, $bits(x), $bits(y), N);\n"
                 "endmodule\n"
                 "module t;\n"
                 "  d #(.T(logic [6:0])) u();\n"
                 "  d #(.T(logic [4:0])) w();\n"
                 "  defparam u.N = 8;\n"
                 "endmodule\n",
                 f),
      "11111111 8 11111111 7 14 8\n111111 6 111111 5 10 4\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
