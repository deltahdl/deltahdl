#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_clocking.h"
#include "parser/ast_stmt.h"
#include "simulator/clocking.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

std::string RunBoundTo(std::string_view signal, SimFixture& f) {
  return RunCapture(
      std::format(
          "typedef struct packed {{ logic [3:0] g, f; }} p_t;\n"
          "typedef struct {{ logic [3:0] g, f; }} u_t;\n"
          "typedef struct {{ logic [3:0] g; u_t in; }} n_t;\n"
          "module sub;\n"
          "  u_t u;\n"
          "endmodule\n"
          "module t;\n"
          "  parameter P = 1;\n"
          "  logic clk = 0;\n"
          "  p_t p, pa[2];\n"
          "  u_t u, ua[2];\n"
          "  n_t n;\n"
          "  logic [3:0] a[2], v;\n"
          "  logic [1:0][3:0] m;\n"
          "  sub c();\n"
          "  clocking cb @(posedge clk);\n"
          "    input #1step i = {0};\n"
          "    output o = {0};\n"
          "    inout b = {0};\n"
          "  endclocking\n"
          "  initial begin\n"
          "    p = 8'hff; pa[0] = 8'hff; pa[1] = 8'hff; m = 8'hff;\n"
          "    u.g = 4'hf; u.f = 4'hf; ua[0].g = 4'hf; ua[0].f = 4'hf;\n"
          "    ua[1].g = 4'hf; ua[1].f = 4'hf; n.g = 4'hf; n.in.g = 4'hf;\n"
          "    n.in.f = 4'hf; a[0] = 4'hf; a[1] = 4'hf; v = 4'hf;\n"
          "    c.u.g = 4'hf; c.u.f = 4'hf;\n"
          "    {0} = 4'h6;\n"
          "    #5 {0} = 4'h1; clk = 1; cb.o <= 4'ha;\n"
          "    #1 $display(\"%h %h %0d\", cb.i, {0}, $countbits({{p, pa[0], "
          "pa[1], u.g, u.f, ua[0].g, ua[0].f, ua[1].g, ua[1].f, n.g, n.in.g, "
          "n.in.f, a[0], a[1], v, m, c.u.g, c.u.f}}, 1'b0));\n"
          "    #4 clk = 0;\n"
          "    #5 clk = 1; cb.b <= 4'h7;\n"
          "    #1 $display(\"%h %h\", cb.b, {0});\n"
          "  end\n"
          "endmodule\n",
          signal),
      f);
}

TEST(ClockingHierExprSim, HierarchicalSignalSampled) {
  ClockingSimFixture f;
  auto* clk = f.ctx.CreateVariable("clk", 1);
  clk->value = MakeLogic4VecVal(f.arena, 1, 0);
  auto* data = f.ctx.CreateVariable("data_in", 8);
  data->value = MakeLogic4VecVal(f.arena, 8, 0xCC);

  ClockingManager cmgr;
  SetupClockingBlock(
      f, cmgr,
      {"cb", Edge::kPosedge, {0}, {0}, "data_in", ClockingDir::kInput});

  SchedulePosedge(f, clk, 10);
  f.scheduler.Run();

  auto sampled = SampledValueOf(cmgr, "cb", "data_in");
  EXPECT_EQ(sampled, 0xCCu);
}

TEST(ClockingHierExprSim, OutputHierSignalDriven) {
  ClockingSimFixture f;
  ClockingManager cmgr;
  TestOutputSkewDrive(f, cmgr, 0xBEu);
}

TEST(ClockingHierExprSim, InoutHierSignalBidirectional) {
  ClockingSimFixture f;
  auto* clk = f.ctx.CreateVariable("clk", 1);
  clk->value = MakeLogic4VecVal(f.arena, 1, 0);
  auto* bidir = f.ctx.CreateVariable("bidir", 8);
  bidir->value = MakeLogic4VecVal(f.arena, 8, 0xEE);

  ClockingManager cmgr;
  SetupClockingBlock(
      f, cmgr,
      {"cb", Edge::kPosedge, {0}, SimTime{2}, "bidir", ClockingDir::kInout});

  SchedulePosedge(f, clk, 10);
  f.scheduler.Run();

  EXPECT_EQ(SampledValueOf(cmgr, "cb", "bidir"), 0xEEu);

  auto* ev = f.scheduler.GetEventPool().Acquire();
  ev->callback = [&cmgr, &f]() { DriveClockvar(f, cmgr, "cb", "bidir", 0x11); };
  f.scheduler.ScheduleEvent(SimTime{20}, Region::kActive, ev);
  f.scheduler.Run();
  EXPECT_EQ(bidir->value.ToUint64(), 0x11u);
}

TEST(ClockingHierExprSim, ClockvarBoundToAnotherNameSamplesIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  logic [3:0] state = 2;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  logic clk = 0;\n"
                       "  sub u();\n"
                       "  clocking cb @(posedge clk);\n"
                       "    input st = u.state;\n"
                       "  endclocking\n"
                       "  always #5 clk = ~clk;\n"
                       "  initial begin\n"
                       "    #7 u.state = 6;\n"
                       "  end\n"
                       "  initial begin\n"
                       "    @(cb); @(cb);\n"
                       "    $display(\"t=%0t st=%0d\", $time, cb.st);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t=15 st=6\n$finish at time 15\n");
}

TEST(ClockingHierExprSim, ProgramClockvarSamplesACrossModuleSignal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module cpu;\n"
                       "  logic [3:0] state = 6;\n"
                       "endmodule\n"
                       "program test(input logic clk);\n"
                       "  clocking cd1 @(posedge clk);\n"
                       "    input state = top.cpu1.state;\n"
                       "  endclocking\n"
                       "  initial begin\n"
                       "    @(cd1);\n"
                       "    $display(\"t=%0t state=%0d\", $time, cd1.state);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endprogram\n"
                       "module top;\n"
                       "  logic clk = 0;\n"
                       "  always #5 clk = ~clk;\n"
                       "  cpu cpu1();\n"
                       "  test main(clk);\n"
                       "endmodule\n",
                       f),
            "t=5 state=6\n$finish at time 5\n");
}

TEST(ClockingHierExprSim, OutputClockvarDrivesTheSignalItsExpressionNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  logic clk = 0; logic [3:0] d;\n"
          "  always #5 clk = ~clk;\n"
          "  always @(d) $display(\"mod d=%0d at %0t\", d, $time);\n"
          "  p pi();\n"
          "endmodule\n"
          "program p;\n"
          "  clocking cb @(posedge top.clk); output d = top.d; endclocking\n"
          "  initial begin @(cb); cb.d <= 4'd5; @(cb); #1; end\n"
          "endprogram\n",
          f),
      "mod d=5 at 5\n");
}

TEST(ClockingHierExprSim, ClockvarBoundToASliceOrConcatenation) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  logic clk = 0;\n"
          "  logic [3:0] opcode = 4'b1010, regA = 4'b0110, regB = 4'b0101;\n"
          "  logic [7:0] q = 8'b11110000;\n"
          "  clocking cb @(posedge clk);\n"
          "    input instr = {opcode, regA, regB[3:1]};\n"
          "    output nib = q[3:0];\n"
          "  endclocking\n"
          "  always #5 clk = ~clk;\n"
          "  initial begin\n"
          "    @(cb);\n"
          "    cb.nib <= 4'b0101;\n"
          "    #1 $display(\"%b %b\", cb.instr, q);\n"
          "    $finish;\n"
          "  end\n"
          "endmodule\n",
          f),
      "10100110010 11110101\n$finish at time 6\n");
}

TEST(ClockingHierExprSim, AnInputBoundToARangeTestSamplesItsResult) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic [3:0] v = 1;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    input r = v inside {[2:3]};\n"
                       "  endclocking\n"
                       "  always #5 clk = ~clk;\n"
                       "  initial begin\n"
                       "    @(cb);\n"
                       "    $display(\"r=%b\", cb.r);\n"
                       "    v = 2;\n"
                       "    #1 $display(\"r=%b\", cb.r);\n"
                       "    @(cb);\n"
                       "    $display(\"r=%b\", cb.r);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "r=0\nr=0\nr=1\n$finish at time 15\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClockingHierExprSim, ADriveThroughAConcatenationSplitsAcrossItsSignals) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  logic [3:0] hi = 0;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic clk = 0;\n"
                       "  logic [3:0] lo = 0, c = 4'b0011;\n"
                       "  logic s = 1;\n"
                       "  sub u();\n"
                       "  always #5 clk = ~clk;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output w = {u.hi, lo[3:2]};\n"
                       "    inout  v = {c, s};\n"
                       "  endclocking\n"
                       "  initial begin\n"
                       "    @(cb);\n"
                       "    $display(\"v=%b\", cb.v);\n"
                       "    cb.w <= 6'b101011;\n"
                       "    cb.v <= 5'b11000;\n"
                       "    @(cb); #1;\n"
                       "    $display(\"hi=%b lo=%b c=%b s=%b\", u.hi, lo, c, "
                       "s);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "v=00111\nhi=1010 lo=1100 c=1100 s=0\n$finish at time 16\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClockingHierExprSim, AMemberOrElementIsSampledAndDrivenAlone) {
  for (const std::string_view kSignal :
       {"p.f", "u.f", "n.in.f", "c.u.f", "a[1]", "a[P]", "m[1]", "m[P]",
        "pa[1].f", "pa[P].f", "ua[1].f", "ua[P].f"}) {
    SimFixture f;
    EXPECT_EQ(RunBoundTo(kSignal, f), "6 a 2\na 7\n") << kSignal;
    EXPECT_FALSE(f.diag.HasErrors()) << kSignal;
  }
}

TEST(ClockingHierExprSim, OneBitIsSampledAndDrivenAlone) {
  for (const std::string_view kSignal :
       {"v[2]", "v[P]", "p.f[3]", "u.f[0]", "a[1][2]", "a[P][1]", "m[1][0]"}) {
    SimFixture f;
    EXPECT_EQ(RunBoundTo(kSignal, f), "0 0 1\n0 1\n") << kSignal;
    EXPECT_FALSE(f.diag.HasErrors()) << kSignal;
  }
}

TEST(ClockingHierExprSim, AVirtualInterfaceReachesTheMembersOfItsInstance) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("interface bus(input logic clk);\n"
                 "  struct { logic [3:0] g, f; } s;\n"
                 "  logic [3:0] a[2], v;\n"
                 "  clocking cb @(posedge clk);\n"
                 "    input i = s.g;\n"
                 "    output o = s.f, e = a[1], b = v[2];\n"
                 "    inout io = a[0];\n"
                 "  endclocking\n"
                 "endinterface\n"
                 "module t;\n"
                 "  logic clk = 0;\n"
                 "  bus b0(clk), b1(clk);\n"
                 "  virtual bus vif;\n"
                 "  initial begin\n"
                 "    vif = b1;\n"
                 "    b0.s.g = 1; b0.s.f = 0; b0.a[0] = 2; b0.a[1] = 0;\n"
                 "    b1.s.g = 9; b1.s.f = 0; b1.a[0] = 3; b1.a[1] = 0;\n"
                 "    b0.v = 0; b1.v = 0;\n"
                 "    #5 clk = 1;\n"
                 "    @(vif.cb);\n"
                 "    $display(\"%h %h\", vif.cb.i, vif.cb.io);\n"
                 "    vif.cb.o <= 4'h6; vif.cb.e <= 4'h7;\n"
                 "    vif.cb.b <= 1'b1; vif.cb.io <= 4'h8;\n"
                 "    #1 $display(\"%h %h %h %b\", b1.s.f, b1.a[0], b1.a[1], "
                 "b1.v);\n"
                 "    $display(\"%h %h %h %b\", b0.s.f, b0.a[0], b0.a[1], "
                 "b0.v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "9 3\n6 8 7 0100\n0 2 0 0000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClockingHierExprSim, AGenerateBlocksExpressionsReadItsIndexAndNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic [3:0] a[2];\n"
                       "  logic [7:0] w = 8'h43;\n"
                       "  for (genvar k = 0; k < 2; k++) begin : g\n"
                       "    struct { logic [3:0] f; } s;\n"
                       "    clocking cb @(posedge clk);\n"
                       "      inout e = a[k], n = w[4*k +: 4], m = s.f;\n"
                       "    endclocking\n"
                       "    initial begin\n"
                       "      a[k] = 4'(k + 1); s.f = 4'(k + 5);\n"
                       "      @(cb);\n"
                       "      cb.e <= 4'(k + 8);\n"
                       "      cb.n <= 4'(k + 10);\n"
                       "      cb.m <= 4'(k + 12);\n"
                       "    end\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #5 clk = 1;\n"
                       "    #1 $display(\"%h%h%h %h%h%h\", g[0].cb.e, "
                       "g[0].cb.n, g[0].cb.m, g[1].cb.e, g[1].cb.n, "
                       "g[1].cb.m);\n"
                       "    $display(\"%h%h %h %h%h\", a[0], a[1], w, "
                       "g[0].s.f, g[1].s.f);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "135 246\n89 ba cd\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClockingHierExprSim, AnInstancesBlockReachesAVariableOfAPackage) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  logic [3:0] x = 3;\n"
                       "endpackage\n"
                       "module sub(input logic clk);\n"
                       "  clocking cb @(posedge clk);\n"
                       "    inout y = pk::x;\n"
                       "  endclocking\n"
                       "  initial begin\n"
                       "    @(cb);\n"
                       "    cb.y <= 9;\n"
                       "    #1 $display(\"%h %h\", cb.y, pk::x);\n"
                       "  end\n"
                       "endmodule\n"
                       "module t;\n"
                       "  logic clk = 0;\n"
                       "  sub u(clk);\n"
                       "  initial #5 clk = 1;\n"
                       "endmodule\n",
                       f),
            "3 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClockingHierExprSim, AnOutputBoundToAMemberKeepsTheValueDrivenAgain) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  struct { logic [7:0] f; } s;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output o = s.f;\n"
                       "  endclocking\n"
                       "  initial begin\n"
                       "    s.f = 8'h11;\n"
                       "    #5 clk = 1; cb.o <= 8'h11;\n"
                       "    #1 $display(\"%h\", s.f);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
