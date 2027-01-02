#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_designs_printing.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(StrengthLostOnAVariable, GateWithAStrengthDrivesTheValue) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic a = 1'b0;\n"
      "  logic v0, v1;\n"
      "  buf (weak0, weak1) g0 (v0, a);\n"
      "  buf (pull0, pull1) g1 (v1, a);\n"
      "  initial begin\n"
      "    #1 $display(\"%b %b\", v0, v1);\n"
      "    a = 1'b1;\n"
      "    #1 $display(\"%b %b\", v0, v1);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "0 0\n1 1\n");
}

TEST(StrengthLostOnAVariable, HighzSideReachesTheVariableAsZ) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic a = 1'b0;\n"
      "  logic v1, v0;\n"
      "  buf (strong0, highz1) g1 (v1, a);\n"
      "  buf (highz0, strong1) g0 (v0, a);\n"
      "  initial begin\n"
      "    #1 $display(\"%b %b\", v1, v0);\n"
      "    a = 1'b1;\n"
      "    #1 $display(\"%b %b\", v1, v0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "0 z\nz 1\n");
}

TEST(StrengthLostOnAVariable, UdpWithAStrengthDrivesTheValue) {
  SimFixture f;
  std::string out = RunCapture(
      "primitive inv(output o, input i);\n"
      "  table\n"
      "    0 : 1;\n"
      "    1 : 0;\n"
      "  endtable\n"
      "endprimitive\n"
      "module t;\n"
      "  logic a = 1'b0;\n"
      "  logic v, h;\n"
      "  inv (weak0, weak1) u (v, a);\n"
      "  inv (highz0, strong1) uh (h, a);\n"
      "  initial begin\n"
      "    #1 $display(\"%b %b\", v, h);\n"
      "    a = 1'b1;\n"
      "    #1 $display(\"%b %b\", v, h);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "1 1\n0 z\n");
}

TEST(StrengthLostOnAVariable, OutputPortNetWithAStrengthDrivesTheValue) {
  SimFixture f;
  std::string out = RunCapture(
      "module src(output wire o, input logic d);\n"
      "  assign (weak0, weak1) o = d;\n"
      "endmodule\n"
      "module t;\n"
      "  logic d = 1'b1;\n"
      "  logic v;\n"
      "  src s(.o(v), .d(d));\n"
      "  initial begin\n"
      "    #1 $display(\"%b\", v);\n"
      "    d = 1'b0;\n"
      "    #1 $display(\"%b\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "1\n0\n");
}

TEST(StrengthLostOnAVariable, AssignmentStrengthOnAVariableIsReported) {
  SimFixture f;
  ElaborateSrc(
      "module t;\n"
      "  logic a, v;\n"
      "  assign (weak0, weak1) v = a;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "drive strength not allowed on continuous assignment to a variable", 3,
      "10.3.4"));
}

TEST(StrengthLostOnAVariable, TwoStateVariableTakesZeroForXAndZ) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic a = 1'b1;\n"
      "  logic unknown = 1'bx;\n"
      "  bit bx, bz;\n"
      "  bit [3:0] bv;\n"
      "  assign bx = unknown;\n"
      "  buf (strong0, highz1) g (bz, a);\n"
      "  assign bv = 4'b1x0z;\n"
      "  initial #1 $display(\"%b %b %b\", bx, bz, bv);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "0 0 1000\n");
}

TEST(StrengthLostOnAVariable, ValueConvertsToTheVariablesType) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  real r;\n"
      "  int up, down, from_unsigned, from_signed;\n"
      "  logic [7:0] narrow;\n"
      "  assign r = 7;\n"
      "  assign up = 2.6;\n"
      "  assign down = -2.5;\n"
      "  assign narrow = 12'hABC;\n"
      "  assign from_unsigned = 8'hFF;\n"
      "  assign from_signed = 8'shFF;\n"
      "  initial #1 $display(\"%0.1f %0d %0d %h %0d %0d\", r, up, down,\n"
      "                      narrow, from_unsigned, from_signed);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "7.0 3 -3 bc 255 -1\n");
}

TEST(StrengthLostOnAVariable, InputPortVariableConvertsTheConnectedValue) {
  SimFixture f;
  std::string out = RunCapture(
      "module sub(input var real r, input var int i);\n"
      "  initial #1 $display(\"%0.1f %0d\", r, i);\n"
      "endmodule\n"
      "module t;\n"
      "  int k = 3;\n"
      "  real h = 2.5;\n"
      "  sub s(.r(k + 1), .i(h));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "4.0 3\n");
}

TEST(NetsAndVariablesSim, ForceOverridesANetAndReleaseRestoresItsResolved) {
  SimFixture f;
  std::string out = RunCapture(
      "module m;\n"
      "  wire w;\n"
      "  assign w = 1'b1;\n"
      "  assign w = 1'bz;\n"
      "  initial begin\n"
      "    #1 $display(\"%b\", w);\n"
      "    force w = 1'b0;\n"
      "    #1 $display(\"%b\", w);\n"
      "    release w;\n"
      "    #1 $display(\"%b\", w);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1\n0\n1\n");
}

TEST(NetsAndVariablesSim, VariableDrivesThePortNetOnTheOtherSide) {
  SimFixture f;
  std::string out = RunCapture(
      "module sub(input wire p, output wire q);\n"
      "  assign q = ~p;\n"
      "endmodule\n"
      "module m;\n"
      "  logic v = 1'b0;\n"
      "  wire o;\n"
      "  sub s(.p(v), .q(o));\n"
      "  initial begin\n"
      "    #1 $display(\"%b\", o);\n"
      "    v = 1'b1;\n"
      "    #1 $display(\"%b\", o);\n"
      "    v = 1'bx;\n"
      "    #1 $display(\"%b\", o);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1\n0\nx\n");
}

TEST(NetsAndVariablesSim, EachSpecializationsStaticTakesItsOwnDriver) {
  SimFixture f;
  std::string out = RunCapture(
      "package pk; class K #(type T = int); static int s; endclass endpackage\n"
      "class X #(type T = int); static int s; endclass\n"
      "class N #(int W = 1); static int s; endclass\n"
      "module m;\n"
      "  assign X#(byte)::s = 4;\n"
      "  assign X#(int)::s = 9;\n"
      "  assign N#(2)::s = 5;\n"
      "  initial N#(3)::s = 7;\n"
      "  assign pk::K#(byte)::s = 6;\n"
      "  initial pk::K#(int)::s = 8;\n"
      "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d\", X#(byte)::s,\n"
      "                     X#(int)::s, N#(2)::s, N#(3)::s, pk::K#(byte)::s,\n"
      "                     pk::K#(int)::s);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4 9 5 7 6 8\n");
}

std::string RunClean(const std::string& design) {
  SimFixture f;
  std::string out = RunCapture(design, f);
  EXPECT_FALSE(f.has_errors) << design;
  return out;
}

std::string RunWithUnitV(const std::string& design) {
  return RunClean("int v = 4;\n" + design);
}

std::vector<std::string> GenerateBlocksReadingAboveTheirOwnV() {
  const std::string kBlock =
      "begin : g\n"
      "    initial $display(\"%0d\", v);\n"
      "    int v = 6;\n"
      "    initial #1 $display(\"%0d\", v);\n"
      "  end\n";
  return {"  if (1) " + kBlock, "  case (1)\n  1: " + kBlock + "  endcase\n",
          "  for (genvar i = 0; i < 1; i++) " + kBlock};
}

constexpr std::string_view kInitializersReadingAboveTheirOwnV =
    "  function automatic int f();\n"
    "    int a = v;\n"
    "    int v = 6;\n"
    "    return a * 10 + v;\n"
    "  endfunction\n"
    "  task automatic t(output int r);\n"
    "    int a = v;\n"
    "    int v = 6;\n"
    "    r = a * 10 + v;\n"
    "  endtask\n"
    "  int y;\n"
    "  initial begin\n"
    "    t(y);\n"
    "    $display(\"%0d %0d\", f(), y);\n"
    "  end\n"
    "  initial begin\n"
    "    automatic int a = v;\n"
    "    automatic int v = 6;\n"
    "    #1 $display(\"%0d\", a * 10 + v);\n"
    "  end\n"
    "endmodule\n";

TEST(NameAboveItsOwnDeclarationSim, AModuleProcedureReadsTheUnitsDeclaration) {
  EXPECT_EQ(RunWithUnitV("module top;\n"
                         "  initial $display(\"%0d\", v);\n"
                         "  int v = 6;\n"
                         "  initial #1 $display(\"%0d\", v);\n"
                         "endmodule\n"),
            "4\n6\n");
}

TEST(NameAboveItsOwnDeclarationSim,
     AModuleContinuousAssignmentReadsTheUnitsDeclaration) {
  EXPECT_EQ(RunWithUnitV("module top;\n"
                         "  int w;\n"
                         "  assign w = v;\n"
                         "  int v = 6;\n"
                         "  int z;\n"
                         "  assign z = v;\n"
                         "  initial #1 $display(\"%0d %0d\", w, z);\n"
                         "endmodule\n"),
            "4 6\n");
}

TEST(NameAboveItsOwnDeclarationSim, AWriteAboveTheDeclarationChangesTheUnits) {
  EXPECT_EQ(RunWithUnitV("module top;\n"
                         "  initial v = 5;\n"
                         "  int v = 6;\n"
                         "  initial #1 $display(\"%0d %0d\", $unit::v, v);\n"
                         "endmodule\n"),
            "5 6\n");
}

TEST(NameAboveItsOwnDeclarationSim,
     AnInterfaceOrProgramReadsTheUnitsDeclaration) {
  for (const char* unit : {"interface", "program"}) {
    EXPECT_EQ(RunWithUnitV(std::format(
                  "{0} w;\n"
                  "  int y, z;\n"
                  "  initial y = v;\n"
                  "  assign z = v;\n"
                  "  int v = 6;\n"
                  "  initial #1 $display(\"%0d %0d %0d\", y, z, v);\n"
                  "end{0}\n"
                  "module top;\n"
                  "  w u();\n"
                  "endmodule\n",
                  unit)),
              "4 4 6\n")
        << unit;
  }
}

TEST(NameAboveItsOwnDeclarationSim, ACheckerReadsTheUnitsDeclaration) {
  const std::string kDesign =
      "int v = 4;\n"
      "checker c;\n"
      "  int z;\n"
      "  assign z = v;\n"
      "  int v = 6;\n"
      "  int y;\n"
      "  assign y = v;\n"
      "endchecker\n"
      "module top;\n"
      "  c u();\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kDesign, "u.z"), 4u);
  EXPECT_EQ(RunAndGet(kDesign, "u.y"), 6u);
}

TEST(NameAboveItsOwnDeclarationSim, AGenerateBlockReadsTheUnitsDeclaration) {
  for (const std::string& generate : GenerateBlocksReadingAboveTheirOwnV()) {
    EXPECT_EQ(RunWithUnitV("module top;\n" + generate + "endmodule\n"),
              "4\n6\n")
        << generate;
  }
  EXPECT_EQ(RunWithUnitV("module top;\n"
                         "  if (1) begin : g\n"
                         "    initial $display(\"%0d\", v);\n"
                         "  end\n"
                         "  int v = 6;\n"
                         "  initial #1 $display(\"%0d\", v);\n"
                         "endmodule\n"),
            "4\n6\n");
}

TEST(NameAboveItsOwnDeclarationSim,
     ASubroutineOrBlockInitializerReadsTheUnitsDeclaration) {
  EXPECT_EQ(RunWithUnitV("module top;\n" +
                         std::string(kInitializersReadingAboveTheirOwnV)),
            "46 46\n46\n");
}

TEST(NameAboveItsOwnDeclarationSim,
     ABlocksOwnDeclarationIsReadAboveTheModulesLaterOne) {
  EXPECT_EQ(RunWithUnitV("module top;\n"
                         "  initial begin\n"
                         "    automatic int v = 5;\n"
                         "    $display(\"%0d\", v);\n"
                         "  end\n"
                         "  int d;\n"
                         "  initial for (int v = 2; v < 3; v++) d = v;\n"
                         "  int v = 6;\n"
                         "  initial #1 $display(\"%0d %0d\", d, v);\n"
                         "endmodule\n"),
            "5\n2 6\n");
}

std::string RunWithUnitP(const std::string& design) {
  return RunClean("parameter int P = 4;\n" + design);
}

constexpr std::string_view kParametersAroundTheirOwnP =
    "  localparam int Q = P;\n"
    "  localparam int P = 6;\n"
    "  localparam int R = P;\n"
    "  initial $display(\"%0d %0d\", Q, R);\n";

TEST(NameAboveItsOwnDeclarationSim, AModuleParameterReadsTheUnitsParameter) {
  EXPECT_EQ(
      RunWithUnitP("module top;\n" + std::string(kParametersAroundTheirOwnP) +
                   "endmodule\n"),
      "4 6\n");
}

TEST(NameAboveItsOwnDeclarationSim,
     AnInterfaceOrProgramParameterReadsTheUnitsParameter) {
  for (const char* unit : {"interface", "program"}) {
    EXPECT_EQ(RunWithUnitP(std::format("{0} w;\n{1}end{0}\n"
                                       "module top;\n"
                                       "  w u();\n"
                                       "endmodule\n",
                                       unit, kParametersAroundTheirOwnP)),
              "4 6\n")
        << unit;
  }
}

TEST(NameAboveItsOwnDeclarationSim,
     AGenerateBlockParameterReadsTheUnitsParameter) {
  EXPECT_EQ(RunWithUnitP("module top;\n"
                         "  if (1) begin : g\n" +
                         std::string(kParametersAroundTheirOwnP) +
                         "  end\n"
                         "endmodule\n"),
            "4 6\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AGenerateBlockReadsTheModulesDeclaration) {
  for (const std::string& generate : GenerateBlocksReadingAboveTheirOwnV()) {
    EXPECT_EQ(
        RunClean("module top;\n  int v = 4;\n" + generate + "endmodule\n"),
        "4\n6\n")
        << generate;
  }
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     ANestedGenerateBlockReadsTheDeclarationAboveIt) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  int v = 2;\n"
                     "  if (1) begin : g\n"
                     "    int v = 4;\n"
                     "    if (1) begin : h\n"
                     "      initial $display(\"%0d\", v);\n"
                     "      int v = 6;\n"
                     "      initial #1 $display(\"%0d\", v);\n"
                     "    end\n"
                     "  end\n"
                     "endmodule\n"),
            "4\n6\n");
  EXPECT_EQ(RunClean("module top;\n"
                     "  int v = 4;\n"
                     "  if (1) begin : g\n"
                     "    if (1) begin : h\n"
                     "      initial $display(\"%0d\", v);\n"
                     "    end\n"
                     "    int v = 6;\n"
                     "    initial #1 $display(\"%0d\", v);\n"
                     "  end\n"
                     "endmodule\n"),
            "4\n6\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AContinuousAssignmentFollowsTheModulesDeclaration) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  int v = 4;\n"
                     "  if (1) begin : g\n"
                     "    int w;\n"
                     "    assign w = v;\n"
                     "    int v = 6;\n"
                     "  end\n"
                     "  initial begin\n"
                     "    #1 $display(\"%0d\", g.w);\n"
                     "    v = 7;\n"
                     "    #1 $display(\"%0d %0d\", g.w, g.v);\n"
                     "  end\n"
                     "endmodule\n"),
            "4\n7 6\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AContinuousAssignmentReadsTheModulesNet) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  wire [7:0] v = 4;\n"
                     "  if (1) begin : g\n"
                     "    wire [7:0] w;\n"
                     "    assign w = v;\n"
                     "    wire [7:0] v = 6;\n"
                     "  end\n"
                     "  initial #1 $display(\"%0d %0d\", g.w, g.v);\n"
                     "endmodule\n"),
            "4 6\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AContinuousAssignmentDrivesTheModulesNet) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  wire [7:0] v;\n"
                     "  if (1) begin : g\n"
                     "    assign v = 5;\n"
                     "    wire [7:0] v = 6;\n"
                     "  end\n"
                     "  initial #1 $display(\"%0d %0d\", v, g.v);\n"
                     "endmodule\n"),
            "5 6\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AContinuousAssignmentWritesTheModulesVariable) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  int v;\n"
                     "  if (1) begin : g\n"
                     "    assign v = 5;\n"
                     "    int v;\n"
                     "  end\n"
                     "  initial #1 $display(\"%0d %0d\", v, g.v);\n"
                     "endmodule\n"),
            "5 0\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AWriteAboveTheDeclarationChangesTheModules) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  int v = 4;\n"
                     "  if (1) begin : g\n"
                     "    initial v = 5;\n"
                     "    int v = 6;\n"
                     "  end\n"
                     "  initial #1 $display(\"%0d %0d\", v, g.v);\n"
                     "endmodule\n"),
            "5 6\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AnInterfaceOrProgramGenerateBlockReadsItsDeclaration) {
  for (const char* unit : {"interface", "program"}) {
    EXPECT_EQ(RunClean(std::format(
                  "{0} w;\n"
                  "  int v = 4;\n"
                  "  if (1) begin : g\n"
                  "    int y, z;\n"
                  "    initial y = v;\n"
                  "    assign z = v;\n"
                  "    int v = 6;\n"
                  "    initial #1 $display(\"%0d %0d %0d\", y, z, v);\n"
                  "  end\n"
                  "end{0}\n"
                  "module top;\n"
                  "  w u();\n"
                  "endmodule\n",
                  unit)),
              "4 4 6\n")
        << unit;
  }
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     ACheckerGenerateBlockReadsItsDeclaration) {
  const std::string kDesign =
      "checker c;\n"
      "  int v = 4;\n"
      "  if (1) begin : g\n"
      "    int z;\n"
      "    assign z = v;\n"
      "    int v = 6;\n"
      "  end\n"
      "endchecker\n"
      "module top;\n"
      "  c u();\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kDesign, "u.g.z"), 4u);
  EXPECT_EQ(RunAndGet(kDesign, "u.g.v"), 6u);
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     ASubroutineOrBlockInitializerReadsTheModulesDeclaration) {
  EXPECT_EQ(RunClean("module top;\n  int v = 4;\n" +
                     std::string(kInitializersReadingAboveTheirOwnV)),
            "46 46\n46\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AnInnerBlockInitializerReadsTheSubroutinesOrBlocksDeclaration) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  function automatic int f();\n"
                     "    int v = 4;\n"
                     "    begin\n"
                     "      automatic int a = v;\n"
                     "      automatic int v = 6;\n"
                     "      return a * 10 + v;\n"
                     "    end\n"
                     "  endfunction\n"
                     "  initial begin\n"
                     "    automatic int v = 4;\n"
                     "    begin\n"
                     "      automatic int a = v;\n"
                     "      automatic int v = 6;\n"
                     "      $display(\"%0d %0d\", f(), a * 10 + v);\n"
                     "    end\n"
                     "  end\n"
                     "endmodule\n"),
            "46 46\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     ATaskEnabledAboveTheBlocksOwnTaskCallsThatTask) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  task t;\n"
                     "    $display(\"module\");\n"
                     "  endtask\n"
                     "  if (1) begin : g\n"
                     "    initial t;\n"
                     "    task t;\n"
                     "      $display(\"block\");\n"
                     "    endtask\n"
                     "  end\n"
                     "endmodule\n"),
            "block\n");
}

struct ShadowedData {
  std::string_view outer;
  std::string_view use;
  std::string_view inner;
  std::string_view shown;
};

constexpr ShadowedData kShadowedData[] = {
    {.outer = "int x [2] = '{1, 2};",
     .use = "x[1] = 7; $display(\"%0d %0d %0d\", x[0], x[1], $size(x));",
     .inner = "int x [3] = '{8, 8, 8};",
     .shown = "1 7 2\n"},
    {.outer = "int x [2] = '{1, 2};",
     .use = "begin automatic int y [2] = x; $display(\"%0d %0d\", y[0], y[1]); "
            "end",
     .inner = "int x [3] = '{8, 8, 8};",
     .shown = "1 2\n"},
    {.outer = "int x [$] = '{1, 2};",
     .use = "x.push_back(5); $display(\"%0d %0d\", x[0], x.size());",
     .inner = "int x [$] = '{8};",
     .shown = "1 3\n"},
    {.outer = "int x [int] = '{3: 4};",
     .use = "$display(\"%0d %0d\", x[3], x.num());",
     .inner = "int x [int] = '{3: 8, 4: 8};",
     .shown = "4 1\n"},
    {.outer = "struct { int a; int b; } x = '{1, 2};",
     .use = "x.a = 6; $display(\"%0d %0d\", x.a, x.b);",
     .inner = "struct { int a; int b; } x = '{8, 8};",
     .shown = "6 2\n"},
    {.outer = "struct packed { logic [3:0] a; logic [3:0] b; } x = 8'h12;",
     .use = "$display(\"%0d %0d\", x.a, x.b);",
     .inner = "struct packed { logic [3:0] a; logic [3:0] b; } x = 8'h88;",
     .shown = "1 2\n"},
    {.outer = "typedef enum { A, B } T; T x = B;",
     .use = "$display(\"%s %0d\", x.name(), x.next());",
     .inner = "typedef enum { C, D } V; V x = C;",
     .shown = "B 0\n"},
    {.outer = "real x = 1.5;",
     .use = "$display(\"%0.2f\", x * 2);",
     .inner = "int x = 8;",
     .shown = "3.00\n"},
    {.outer = "string x = \"abc\";",
     .use = "$display(\"%0d %s %s\", x.len(), x[1], x);",
     .inner = "string x = \"zzzzz\";",
     .shown = "3 b abc\n"},
    {.outer = "K x = new(4);",
     .use = "$display(\"%0d %0d\", x.p, x.twice());",
     .inner = "K x = new(8);",
     .shown = "4 8\n"}};

constexpr std::string_view kShadowedClass =
    "class K;\n"
    "  int p;\n"
    "  function new(int v); p = v; endfunction\n"
    "  function int twice(); return p * 2; endfunction\n"
    "endclass\n";

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     EveryKindOfDataIsTheEnclosingScopes) {
  for (const ShadowedData& data : kShadowedData) {
    EXPECT_EQ(
        RunClean(std::format("{}module top;\n"
                             "  {}\n"
                             "  if (1) begin : g\n"
                             "    initial begin #1 {} end\n"
                             "    {}\n"
                             "  end\n"
                             "endmodule\n",
                             kShadowedClass, data.outer, data.use, data.inner)),
        data.shown);
  }
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     EveryKindOfDataIsTheOneAnImportOrTheUnitOffers) {
  for (const ShadowedData& data : kShadowedData) {
    const std::string kBlock = std::format(
        "  if (1) begin : g\n"
        "    initial begin #1 {} end\n"
        "    {}\n"
        "  end\n"
        "endmodule\n",
        data.use, data.inner);
    EXPECT_EQ(RunClean(std::format("package pk;\n"
                                   "  {}\n"
                                   "  {}\n"
                                   "endpackage\n"
                                   "module top;\n"
                                   "  import pk::*;\n"
                                   "{}",
                                   kShadowedClass, data.outer, kBlock)),
              data.shown);
    EXPECT_EQ(RunClean(std::format("{}{}\nmodule top;\n{}", kShadowedClass,
                                   data.outer, kBlock)),
              data.shown);
  }
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AnEventIsTheEnclosingScopes) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  event x;\n"
                     "  initial #2 -> x;\n"
                     "  if (1) begin : g\n"
                     "    initial begin\n"
                     "      @(x) $display(\"%0t %0d\", $time, x.triggered);\n"
                     "    end\n"
                     "    event x;\n"
                     "    initial #1 -> x;\n"
                     "  end\n"
                     "endmodule\n"),
            "2 1\n");
}

constexpr std::string_view kBlockWithItsOwnP =
    "  if (1) begin : g\n"
    "    localparam int Q = P;\n"
    "    localparam int P = 6;\n"
    "    localparam int R = P;\n"
    "    initial $display(\"%0d %0d\", Q, R);\n"
    "  end\n";

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AGenerateBlockReadsAParameterOfThePortList) {
  for (std::string_view kind : {"module", "interface", "program"}) {
    for (std::string_view port : {"int P = 4", "localparam int P = 4"}) {
      EXPECT_EQ(RunClean(std::format("{0} c #({1}) ();\n{2}end{0}\n"
                                     "module top;\n  c u ();\nendmodule\n",
                                     kind, port, kBlockWithItsOwnP)),
                "4 6\n");
    }
    EXPECT_EQ(RunClean(std::format("{0} c #(int P = 4) ();\n{1}end{0}\n"
                                   "module top;\n  c #(9) u ();\nendmodule\n",
                                   kind, kBlockWithItsOwnP)),
              "9 6\n");
    EXPECT_EQ(RunClean(std::format("{0} c ();\n  localparam int P = 4;\n{1}"
                                   "end{0}\n"
                                   "module top;\n  c u ();\nendmodule\n",
                                   kind, kBlockWithItsOwnP)),
              "4 6\n");
  }
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AProcedureASubroutineAndAMethodReadAParameterOfThePortList) {
  EXPECT_EQ(RunClean("class C #(int P = 4);\n"
                     "  function int f();\n"
                     "    int q = P;\n"
                     "    int P = 6;\n"
                     "    return q * 10 + P;\n"
                     "  endfunction\n"
                     "endclass\n"
                     "module top #(int P = 4) ();\n"
                     "  C #(5) c = new;\n"
                     "  function automatic int f();\n"
                     "    int q = P;\n"
                     "    int P = 6;\n"
                     "    return q * 10 + P;\n"
                     "  endfunction\n"
                     "  initial begin\n"
                     "    automatic int q = P;\n"
                     "    automatic int P = 6;\n"
                     "    $display(\"%0d %0d %0d\", q * 10 + P, f(), c.f());\n"
                     "  end\n"
                     "endmodule\n"),
            "46 46 56\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AnInterfaceOrANamedBlockIsTheEnclosingScopes) {
  struct Named {
    std::string_view outer;
    std::string_view use;
    std::string_view inner;
  };
  for (const Named& named :
       {Named{.outer = "I i(); virtual I x = i;",
              .use = "x.v = 4; $display(\"%0d\", i.v);",
              .inner = "int x = 1;"},
        Named{.outer = "I x();",
              .use = "x.v = 4; $display(\"%0d\", x.v);",
              .inner = "I x();"},
        Named{.outer = "if (1) begin : x int v = 4; end",
              .use = "$display(\"%0d\", x.v);",
              .inner = "if (1) begin : x int v = 8; end"}}) {
    EXPECT_EQ(RunClean(std::format("interface I; int v; endinterface\n"
                                   "module top;\n"
                                   "  {}\n"
                                   "  if (1) begin : g\n"
                                   "    initial begin #1 {} end\n"
                                   "    {}\n"
                                   "  end\n"
                                   "endmodule\n",
                                   named.outer, named.use, named.inner)),
              "4\n");
  }
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AnEnumerationConstantIsTheEnclosingScopes) {
  for (std::string_view outer :
       {"enum { A, B } e = B;", "typedef enum { A, B } T;", "import pk::*;"}) {
    EXPECT_EQ(
        RunClean(std::format("package pk;\n"
                             "  typedef enum {{ A, B }} T;\n"
                             "endpackage\n"
                             "module top;\n"
                             "  {}\n"
                             "  if (1) begin : g\n"
                             "    wire [3:0] w;\n"
                             "    assign w = B;\n"
                             "    initial #1 $display(\"%0d %0d\", B, w);\n"
                             "    int B = 8;\n"
                             "  end\n"
                             "endmodule\n",
                             outer)),
        "1 1\n");
  }
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     EveryKindOfGenerateBlockReadsAConstantOfTheBody) {
  constexpr std::string_view kReads =
      "begin : g\n"
      "    localparam int Q = P;\n"
      "    wire [7:0] w;\n"
      "    assign w = P;\n"
      "    logic [P:0] v;\n"
      "    initial #1 $display(\"%0d %0d %0d %0d\", Q, w, $bits(v), P);\n"
      "    localparam int P = 6;\n"
      "  end\n";
  constexpr std::string_view kOuter = "localparam int P = 4;\n  ";
  for (std::string_view kind : {"module", "interface", "program"}) {
    for (const std::string& body :
         {std::format("{}if (1) {}", kOuter, kReads),
          std::format("{}for (genvar i = 0; i < 1; i++) {}", kOuter, kReads),
          std::format("{}case (1)\n  1: {}  endcase\n", kOuter, kReads),
          std::format("if (1) begin : h\n  {}if (1) {}  end\n", kOuter,
                      kReads)}) {
      EXPECT_EQ(RunClean(std::format("{0} c ();\n  {1}end{0}\n"
                                     "module top;\n  c u ();\nendmodule\n",
                                     kind, body)),
                "4 4 5 4\n");
    }
  }
}

TEST(NameAboveItsOwnDeclarationSim, AConstantBelowTheUseIsNoneAboveIt) {
  constexpr std::string_view kBlock =
      "  if (1) begin : g\n"
      "    initial $display(\"%0d\", B);\n"
      "    int B = 8;\n"
      "  end\n";
  EXPECT_EQ(RunClean(std::format("module top;\n  enum {{A, B}} e;\n{}"
                                 "endmodule\n",
                                 kBlock)),
            "1\n");
  SimFixture f;
  ElaborateSrc(
      std::format("module top;\n{}  enum {{A, B}} e;\nendmodule\n", kBlock), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'B' is used before its declaration", 3, "6.5"));
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     AnEventSetAboveTheDeclarationIsTheEnclosingScopes) {
  EXPECT_EQ(RunClean("module top;\n"
                     "  event x, y;\n"
                     "  initial @y $display(\"%0t\", $time);\n"
                     "  if (1) begin : g\n"
                     "    initial begin\n"
                     "      x = y;\n"
                     "      #3 -> x;\n"
                     "    end\n"
                     "    event x;\n"
                     "    initial #1 -> x;\n"
                     "  end\n"
                     "endmodule\n"),
            "3\n");
  EXPECT_EQ(RunClean("module top;\n"
                     "  event x, y;\n"
                     "  task automatic merge(inout event e); e = y; endtask\n"
                     "  initial @y $display(\"%0t\", $time);\n"
                     "  if (1) begin : g\n"
                     "    initial begin\n"
                     "      merge(x);\n"
                     "      #3 -> x;\n"
                     "    end\n"
                     "    event x;\n"
                     "    initial #1 -> x;\n"
                     "  end\n"
                     "endmodule\n"),
            "3\n");
}

TEST(NameAboveItsOwnDeclarationInAnEnclosingScopeSim,
     ACallThroughANullHandleNamesTheHandleAsWritten) {
  SimFixture f;
  RunCapture(
      "class K;\n"
      "  int v;\n"
      "  function void set(); v = 1; endfunction\n"
      "endclass\n"
      "module top;\n"
      "  K x;\n"
      "  if (1) begin : g\n"
      "    initial x.set();\n"
      "    K x = new;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "method 'set' called through the null handle 'x'",
                            8, "8.4"));
}

TEST(PartOfAnInputVariable, TheBitsBesideThePortAreFree) {
  ExpectEachPrints({
      {R"(module mid(input .w(x[0]));
  logic [2:0] x;
  assign x[1] = 1;
  initial x[2] = 0;
endmodule
module t;
  mid m(.w(1'b1));
  initial #1 $display("%b", m.x);
endmodule
)",
       "011\n"},
  });
}

TEST(PrimitiveOutputOnAPath, AUserDefinedPrimitiveMeetsTheOtherDrivers) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(primitive one(output o, input i);
  table
    0 : 1;
    1 : 1;
  endtable
endprimitive
module leaf;
  wire w;
  wire [1:0] v;
endmodule
module t;
  leaf l();
  one (l.w, 1'b0);
  one (l.v[1], 1'b0);
  assign l.w = 0;
  assign l.v[1] = 0;
  initial #1 $display("%b %b", l.w, l.v[1]);
endmodule
)",
                       f),
            "x x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
