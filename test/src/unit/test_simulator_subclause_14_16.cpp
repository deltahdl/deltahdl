#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_clocking.h"
#include "helpers_reported_error.h"
#include "parser/ast_stmt.h"
#include "simulator/clocking.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(SyncDriveSim, OutputDriveZeroSkewSchedulesReNBA) {
  ClockingSimFixture f;
  auto* clk = f.ctx.CreateVariable("clk", 1);
  clk->value = MakeLogic4VecVal(f.arena, 1, 0);
  auto* out = f.ctx.CreateVariable("out_data", 8);
  out->value = MakeLogic4VecVal(f.arena, 8, 0);

  ClockingManager cmgr;
  ClockingBlock block;
  block.name = "cb";
  block.clock_signal = "clk";
  block.clock_edge = Edge::kPosedge;
  block.default_input_skew = SimTime{0};
  block.default_output_skew = SimTime{0};

  ClockingSignal sig;
  sig.signal_name = "out_data";
  sig.direction = ClockingDir::kOutput;
  block.signals.push_back(sig);
  cmgr.Register(block);
  cmgr.Attach(f.ctx, f.scheduler);

  auto* ev = f.scheduler.GetEventPool().Acquire();
  ev->callback = [&cmgr, &f]() {
    DriveClockvar(f, cmgr, "cb", "out_data", 0xFE);
  };
  f.scheduler.ScheduleEvent(SimTime{5}, Region::kActive, ev);
  f.scheduler.Run();

  EXPECT_EQ(out->value.ToUint64(), 0xFEu);
}

TEST(SyncDriveSim, OutputDriveWithNonzeroSkew) {
  ClockingSimFixture f;
  auto* clk = f.ctx.CreateVariable("clk", 1);
  clk->value = MakeLogic4VecVal(f.arena, 1, 0);
  auto* out = f.ctx.CreateVariable("data_out", 8);
  out->value = MakeLogic4VecVal(f.arena, 8, 0);

  ClockingManager cmgr;
  SetupClockingBlock(f, cmgr,
                     {"cb",
                      Edge::kPosedge,
                      {0},
                      SimTime{3},
                      "data_out",
                      ClockingDir::kOutput});

  auto* ev = f.scheduler.GetEventPool().Acquire();
  ev->callback = [&cmgr, &f]() {
    DriveClockvar(f, cmgr, "cb", "data_out", 0x55);
  };
  f.scheduler.ScheduleEvent(SimTime{10}, Region::kActive, ev);
  f.scheduler.Run();

  EXPECT_EQ(out->value.ToUint64(), 0x55u);
}

TEST(SyncDriveSim, LastDriveWinsInSameTimestep) {
  ClockingSimFixture f;
  auto* clk = f.ctx.CreateVariable("clk", 1);
  clk->value = MakeLogic4VecVal(f.arena, 1, 0);
  auto* out = f.ctx.CreateVariable("nibble", 4);
  out->value = MakeLogic4VecVal(f.arena, 4, 0);

  ClockingManager cmgr;
  ClockingBlock block;
  block.name = "cb";
  block.clock_signal = "clk";
  block.clock_edge = Edge::kPosedge;
  block.default_input_skew = SimTime{0};
  block.default_output_skew = SimTime{0};

  ClockingSignal sig;
  sig.signal_name = "nibble";
  sig.direction = ClockingDir::kOutput;
  block.signals.push_back(sig);
  cmgr.Register(block);
  cmgr.Attach(f.ctx, f.scheduler);

  auto* ev = f.scheduler.GetEventPool().Acquire();
  ev->callback = [&cmgr, &f]() {
    DriveClockvar(f, cmgr, "cb", "nibble", 0x05);
    DriveClockvar(f, cmgr, "cb", "nibble", 0x03);
  };
  f.scheduler.ScheduleEvent(SimTime{5}, Region::kActive, ev);
  f.scheduler.Run();

  EXPECT_EQ(out->value.ToUint64(), 0x03u);
}

TEST(SyncDriveSim, DriveRegionIsAlwaysReNBA) {
  EXPECT_EQ(SynchronousDriveRegion(), Region::kReNBA);
}

TEST(SyncDriveSim, NonCoincidentDriveDefersToNextClockingEvent) {
  SimTime now{10};
  SimTime next_event{20};
  SimTime skew{2};
  EXPECT_EQ(SynchronousDriveEffectiveTime(now, true, next_event, skew).ticks,
            uint64_t{12});
  EXPECT_EQ(SynchronousDriveEffectiveTime(now, false, next_event, skew).ticks,
            uint64_t{22});
}

TEST(SyncDriveSim, AClockvarsNetDriverStartsAtZAndDrivesWithStrongStrength) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  logic clk = 0;\n"
                       "  always #5 clk = ~clk;\n"
                       "  tri1 w;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output w;\n"
                       "  endclocking\n"
                       "  initial begin\n"
                       "    #1 $display(\"%b\", w);\n"
                       "    @(cb);\n"
                       "    cb.w <= 1'b0;\n"
                       "    #1 $display(\"%b\", w);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n0\n$finish at time 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, SynchronousDriveFromSourceDrivesTheSignal) {
  SimFixture f;
  auto* sig = RunAndFindVar(
      "module t;\n"
      "  logic clk = 1'b0;\n"
      "  logic [7:0] sig = 8'h00;\n"
      "  clocking cb @(posedge clk);\n"
      "    output sig;\n"
      "  endclocking\n"
      "  initial begin\n"
      "    #5 clk = 1'b1;\n"
      "    cb.sig <= 8'hFE;\n"
      "    #5 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "sig");
  ASSERT_NE(sig, nullptr);
  EXPECT_EQ(sig->value.ToUint64(), 0xFEu);
}

TEST(SyncDriveSim, DriveToAnInputClockvarLeavesTheSignalAlone) {
  SimFixture f;
  auto* sig = RunAndFindVar(
      "module t;\n"
      "  logic clk = 1'b0;\n"
      "  logic [7:0] sig = 8'h11;\n"
      "  clocking cb @(posedge clk);\n"
      "    input sig;\n"
      "  endclocking\n"
      "  initial begin\n"
      "    #5 clk = 1'b1;\n"
      "    cb.sig <= 8'hFE;\n"
      "    #5 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "sig");
  ASSERT_NE(sig, nullptr);
  EXPECT_EQ(sig->value.ToUint64(), 0x11u);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "write to input clockvar 'cb.sig'", 9, "14.3"));
}

TEST(SyncDriveSim, AChildInstancesClockvarDrivesThatInstancesSignal) {
  SimFixture f;
  auto* sig = RunAndFindVar(
      "module leaf(input logic clk);\n"
      "  logic [7:0] sig = 8'h00;\n"
      "  clocking cb @(posedge clk);\n"
      "    output sig;\n"
      "  endclocking\n"
      "  initial #5 cb.sig <= 8'hFE;\n"
      "endmodule\n"
      "module top;\n"
      "  logic clk = 1'b0;\n"
      "  leaf u(.clk(clk));\n"
      "  initial #7 clk = 1'b1;\n"
      "  initial #10 $finish;\n"
      "endmodule\n",
      f, "u.sig");
  ASSERT_NE(sig, nullptr);
  EXPECT_EQ(sig->value.ToUint64(), 0xFEu);
}

TEST(SyncDriveSim, TwoInstancesOfOneCellDriveTheirOwnSignals) {
  const char* const kSrc =
      "module leaf(input logic clk);\n"
      "  logic [7:0] sig = 8'h11;\n"
      "  clocking cb @(posedge clk);\n"
      "    output sig;\n"
      "  endclocking\n"
      "  always @(posedge clk) cb.sig <= 8'hFE;\n"
      "endmodule\n"
      "module top;\n"
      "  logic clk1 = 1'b0;\n"
      "  logic clk2 = 1'b0;\n"
      "  leaf u1(.clk(clk1));\n"
      "  leaf u2(.clk(clk2));\n"
      "  initial begin\n"
      "    #5 clk1 = 1'b1;\n"
      "    #10 $finish;\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  auto* driven = RunAndFindVar(kSrc, f, "u1.sig");
  ASSERT_NE(driven, nullptr);
  EXPECT_EQ(driven->value.ToUint64(), 0xFEu);
  auto* untouched = f.ctx.FindVariable("u2.sig");
  ASSERT_NE(untouched, nullptr);
  EXPECT_EQ(untouched->value.ToUint64(), 0x11u);
}

TEST(SyncDriveSim, DriveUpdateWakesEventControlsOnTheSignal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic clk = 0;\n"
                 "  logic [7:0] q = 1;\n"
                 "  clocking cb @(posedge clk);\n"
                 "    output q;\n"
                 "  endclocking\n"
                 "  always #5 clk = ~clk;\n"
                 "  always @(q) $display(\"always@q t=%0t q=%0d\", $time, q);\n"
                 "  initial begin\n"
                 "    @(q); $display(\"initial@q t=%0t q=%0d\", $time, q);\n"
                 "  end\n"
                 "  initial begin\n"
                 "    @(posedge clk);\n"
                 "    cb.q <= 9;\n"
                 "    #20 $finish;\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "always@q t=5 q=9\ninitial@q t=5 q=9\n$finish at time 25\n");
}

TEST(SyncDriveSim, DriveUpdatePropagatesThroughPortAndAssign) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module dut(input logic clk, input logic [7:0] in);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic clk = 0;\n"
                       "  logic [7:0] din = 0;\n"
                       "  wire [7:0] w = din;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output din;\n"
                       "  endclocking\n"
                       "  always #5 clk = ~clk;\n"
                       "  dut u_dut(clk, din);\n"
                       "  initial begin\n"
                       "    @(cb); cb.din <= 55;\n"
                       "    #2 $display(\"top t=%0t din=%0d u_dut.in=%0d "
                       "w=%0d\", $time, din, u_dut.in, w);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "top t=7 din=55 u_dut.in=55 w=55\n$finish at time 7\n");
}

TEST(SyncDriveSim, ProgramDriveReachesTheDesignAtTheNextEdge) {
  SimFixture f;
  EXPECT_EQ(RunCapture("program tb(input logic clk, output logic [7:0] din);\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output din;\n"
                       "  endclocking\n"
                       "  initial begin\n"
                       "    din = 0;\n"
                       "    @(cb);\n"
                       "    cb.din <= 55;\n"
                       "    repeat (3) @(cb);\n"
                       "  end\n"
                       "endprogram\n"
                       "module dut(input logic clk, input logic [7:0] in);\n"
                       "  always @(posedge clk) if (in == 55) begin\n"
                       "    $display(\"dut t=%0t in=%0d\", $time, in);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic clk = 0;\n"
                       "  logic [7:0] din;\n"
                       "  always #5 clk = ~clk;\n"
                       "  tb u_tb(clk, din);\n"
                       "  dut u_dut(clk, din);\n"
                       "  initial #40 $finish;\n"
                       "endmodule\n",
                       f),
            "dut t=15 in=55\n$finish at time 15\n");
}

TEST(SyncDriveSim, DriveWithACycleDelayMaturesThatManyCyclesLater) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic [7:0] v = 1, w = 0, r = 5;\n"
                       "  default clocking cb @(posedge clk);\n"
                       "    output v, w;\n"
                       "  endclocking\n"
                       "  always #5 clk = ~clk;\n"
                       "  initial begin @(cb); cb.v <= ##2 r; r = 6; end\n"
                       "  initial begin\n"
                       "    ##1; cb.w <= 1; cb.w <= ##2 3; ##1 cb.w <= 2;\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #6 $write(\"%0d %0d \", v, w);\n"
                       "    #10 $write(\"%0d %0d \", v, w);\n"
                       "    #10 $display(\"%0d %0d\", v, w);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1 1 2 5 3\n$finish at time 26\n");
}

TEST(SyncDriveSim, DriveToABitSelectOrSliceOfAClockvar) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic [7:0] q = 8'b00000000;\n"
                       "  int i = 2;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output q;\n"
                       "  endclocking\n"
                       "  always #5 clk = ~clk;\n"
                       "  initial begin\n"
                       "    @(cb);\n"
                       "    cb.q[i] <= 1'b1;\n"
                       "    cb.q[7:4] <= 4'b1010;\n"
                       "    cb.q[1:0] <= ##1 2'b11;\n"
                       "    i = 0;\n"
                       "    #1 $write(\"%b \", q);\n"
                       "    #10 $display(\"%b\", q);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "10100100 10100111\n$finish at time 16\n");
}

TEST(SyncDriveSim, DriveBetweenClockingEventsMaturesAtTheNextEvent) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic [7:0] v = 0, r = 5;\n"
                       "  default clocking cb @(posedge clk);\n"
                       "    output v;\n"
                       "  endclocking\n"
                       "  always #5 clk = ~clk;\n"
                       "  initial begin\n"
                       "    #3 cb.v <= r;\n"
                       "    r = 6;\n"
                       "    #1 $write(\"%0d \", v);\n"
                       "    #2 $display(\"%0d\", v);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 5\n$finish at time 6\n");
}

TEST(SyncDriveSim,
     DISABLED_ACycleDelayedDriveBetweenEventsMaturesAtTheNthEvent) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  logic clk = 0;\n"
          "  always #5 clk = ~clk;\n"
          "  logic [7:0] v = 0, p = 0, q = 0, r = 0, s = 0, z = 0, k = 0;\n"
          "  int tp, tq, tr, ts, tz, tk;\n"
          "  string log = \"\";\n"
          "  default clocking cb @(posedge clk);\n"
          "    output v;\n"
          "  endclocking\n"
          "  clocking c2 @(posedge clk); output p, r, s, k; endclocking\n"
          "  clocking c3 @(posedge clk); output #2 q, z; endclocking\n"
          "  always @(v) log = {log, $sformatf(\"%0t:%0d \", $time, v)};\n"
          "  always @(p) tp = $time;\n"
          "  always @(q) tq = $time;\n"
          "  always @(r) tr = $time;\n"
          "  always @(s) ts = $time;\n"
          "  always @(z) tz = $time;\n"
          "  always @(k) tk = $time;\n"
          "  initial begin\n"
          "    ##1;\n"
          "    cb.v <= 1;\n"
          "    cb.v <= ##2 2;\n"
          "    #1 cb.v <= ##2 3;\n"
          "    ##1 cb.v <= ##1 4;\n"
          "  end\n"
          "  initial begin\n"
          "    #7;\n"
          "    c2.p <= ##3 1;\n"
          "    c3.q <= ##2 1;\n"
          "    c2.s <= 1;\n"
          "    c2.k <= ##1 1;\n"
          "  end\n"
          "  initial begin\n"
          "    @(c2);\n"
          "    c2.r <= ##2 1;\n"
          "    c3.z <= ##2 1;\n"
          "  end\n"
          "  initial #50 begin\n"
          "    $display(\"%s\", log);\n"
          "    $display(\"p%0d q%0d r%0d s%0d z%0d k%0d\", tp, tq, tr, ts, tz, "
          "tk);\n"
          "    $finish;\n"
          "  end\n"
          "endmodule\n",
          f),
      "5:1 25:4 \np35 q27 r25 s15 z27 k15\n$finish at time 50\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim,
     DISABLED_AProgramsCycleDelayedDriveBetweenEventsMaturesAtTheNthEvent) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("program tb(input logic clk, output logic [7:0] p, q);\n"
                 "  clocking c2 @(posedge clk); output p; endclocking\n"
                 "  clocking c3 @(posedge clk); output #2 q; endclocking\n"
                 "  initial begin\n"
                 "    #7;\n"
                 "    c2.p <= ##3 1;\n"
                 "    c3.q <= ##2 1;\n"
                 "    #45;\n"
                 "  end\n"
                 "endprogram\n"
                 "module m;\n"
                 "  logic clk = 0;\n"
                 "  always #5 clk = ~clk;\n"
                 "  logic [7:0] p, q;\n"
                 "  int tp, tq;\n"
                 "  tb t(clk, p, q);\n"
                 "  always @(p) if (p == 1) tp = $time;\n"
                 "  always @(q) if (q == 1) tq = $time;\n"
                 "  initial #50 $display(\"p%0d q%0d\", tp, tq);\n"
                 "endmodule\n",
                 f),
      "p35 q27\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, ADriveThroughAnotherScopesPathDrivesAtTheNextEvent) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "module unit(input logic clk);\n"
                "  logic [7:0] a = 0, c = 0, d = 0, e = 0, io = 0;\n"
                "  clocking cb @(posedge clk);\n"
                "    output a, c, d, e;\n"
                "    inout io;\n"
                "  endclocking\n"
                "endmodule\n"
                "module own(input logic clk);\n"
                "  logic [7:0] b = 0;\n"
                "  clocking cb @(posedge clk);\n"
                "    output b;\n"
                "  endclocking\n"
                "  initial #7 top.o.cb.b <= 8'd4;\n"
                "endmodule\n"
                "module top;\n"
                "  logic clk = 0;\n"
                "  always #5 clk = ~clk;\n"
                "  unit u(clk);\n"
                "  own o(clk);\n"
                "  initial begin\n"
                "    #7;\n"
                "    u.cb.a <= 8'd1;\n"
                "    u.cb.c[3] <= 1'b1;\n"
                "    u.cb.d[7:4] <= 4'hf;\n"
                "    u.cb.io <= 8'd9;\n"
                "  end\n"
                "endmodule\n"
                "module other;\n"
                "  initial #7 top.u.cb.e <= 8'd5;\n"
                "  initial begin\n"
                "    #12 $display(\"a%0d c%h d%h io%0d e%0d b%0d\", top.u.a, "
                "top.u.c, top.u.d, top.u.io, top.u.e, top.o.b);\n"
                "    #5 $display(\"a%0d c%h d%h io%0d e%0d b%0d\", top.u.a, "
                "top.u.c, top.u.d, top.u.io, top.u.e, top.o.b);\n"
                "    $finish;\n"
                "  end\n"
                "endmodule\n",
                f),
            "a0 c00 d00 io0 e0 b0\na1 c08 df0 io9 e5 b4\n$finish at time 17\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, AProgramDrivesAModulesClockvarThroughItsPath) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module dut(input logic clk);\n"
                       "  logic [7:0] a = 0;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output a;\n"
                       "  endclocking\n"
                       "endmodule\n"
                       "program tb;\n"
                       "  initial begin\n"
                       "    #7 top.u.cb.a <= 8'd7;\n"
                       "    #20;\n"
                       "  end\n"
                       "endprogram\n"
                       "module top;\n"
                       "  logic clk = 0;\n"
                       "  always #5 clk = ~clk;\n"
                       "  dut u(clk);\n"
                       "  tb t();\n"
                       "  initial #20 $display(\"a%0d\", u.a);\n"
                       "endmodule\n",
                       f),
            "a7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, DISABLED_AnOwnScopePathAndHierarchicalCycleDelaysDrive) {
  SimFixture f;
  EXPECT_EQ(
      RunCaptureAllTops(
          "module unit(input logic clk);\n"
          "  logic [7:0] b = 0, f = 0, g = 0;\n"
          "  clocking cb @(posedge clk);\n"
          "    output b, f, g;\n"
          "  endclocking\n"
          "endmodule\n"
          "module own(input logic clk);\n"
          "  logic [7:0] a = 0, n = 0;\n"
          "  clocking cb @(posedge clk);\n"
          "    output a, n;\n"
          "  endclocking\n"
          "  initial begin\n"
          "    #7;\n"
          "    own.cb.a <= 8'd3;\n"
          "    top.o.cb.n <= ##2 8'd8;\n"
          "  end\n"
          "endmodule\n"
          "module top;\n"
          "  logic clk = 0;\n"
          "  always #5 clk = ~clk;\n"
          "  unit u(clk);\n"
          "  own o(clk);\n"
          "  initial #7 u.cb.b <= ##2 8'd2;\n"
          "  initial #7 u.cb.g[1:0] <= ##2 2'd3;\n"
          "endmodule\n"
          "module other;\n"
          "  initial #7 top.u.cb.f <= ##2 8'd6;\n"
          "  initial begin\n"
          "    #10 $display(\"a%0d b%0d f%0d g%0d n%0d\", top.o.a, "
          "top.u.b, top.u.f, top.u.g, top.o.n);\n"
          "    #10 $display(\"a%0d b%0d f%0d g%0d n%0d\", top.o.a, "
          "top.u.b, top.u.f, top.u.g, top.o.n);\n"
          "    #10 $display(\"a%0d b%0d f%0d g%0d n%0d\", top.o.a, "
          "top.u.b, top.u.f, top.u.g, top.o.n);\n"
          "    $finish;\n"
          "  end\n"
          "endmodule\n",
          f),
      "a0 b0 f0 g0 n0\na3 b0 f0 g0 n0\na3 b2 f6 g3 n8\n$finish at time 30\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, ASelectOfAClockvarDrivesPartOfTheSignalItIsBoundTo) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  logic clk = 0;\n"
                       "  struct { logic [3:0] g, f; } s;\n"
                       "  logic [3:0] a[2], v = 0;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output o = s.f, e = a[1], r = v;\n"
                       "  endclocking\n"
                       "  initial begin\n"
                       "    s.g = 0; s.f = 0; a[0] = 0; a[1] = 0;\n"
                       "    cb.o[1:0] <= 2'b11;\n"
                       "    cb.e[3] <= 1'b1;\n"
                       "    cb.r[2] <= 1'b1;\n"
                       "    #5 clk = 1;\n"
                       "    #1 $display(\"%h%h %h%h %h\", s.g, s.f, a[0], "
                       "a[1], v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "03 08 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, AClockvarOfTheEmptyNameIsDrivenAtTheClock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  logic clk = 0, data = 0;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output \\  = data;\n"
                       "  endclocking\n"
                       "  initial begin\n"
                       "    cb.\\  <= 1'b1;\n"
                       "    #1 $display(\"%b\", data);\n"
                       "    clk = 1;\n"
                       "    #1 $display(\"%b\", data);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, ALocalVariableHidesTheClockingBlockOfItsName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  typedef struct packed { logic f; } s_t;\n"
                       "  logic clk = 0, v;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output v;\n"
                       "  endclocking\n"
                       "  initial begin : b\n"
                       "    s_t cb;\n"
                       "    cb.f <= 1'b1;\n"
                       "    #1 $display(\"%b\", cb);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, ADriveOfTheValueAlreadyHeldChangesNothing) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic [7:0] sig = 8'h11;\n"
                       "  int n = 0;\n"
                       "  clocking cb @(posedge clk); output sig; endclocking\n"
                       "  always @(sig) n++;\n"
                       "  initial begin\n"
                       "    #5 clk = 1; cb.sig <= 8'h11;\n"
                       "    #1 $display(\"%0d\", n);\n"
                       "    clk = 0;\n"
                       "    #4 clk = 1; cb.sig <= 8'h12;\n"
                       "    #1 $display(\"%0d\", n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct DrivenSignal {
  std::string_view declared;
  std::string_view bound;
  std::string_view shown;
};

TEST(SyncDriveSim, ADriveIsSizedAndExtendedAsAnAssignmentToItsSignal) {
  constexpr DrivenSignal kSignals[] = {
      {.declared = "logic [15:0] o;", .bound = "output o", .shown = "o"},
      {.declared = "logic [15:0] o;", .bound = "inout o", .shown = "o"},
      {.declared = "struct { logic [3:0] g; logic [15:0] f; } s;",
       .bound = "output o = s.f",
       .shown = "s.f"},
      {.declared = "logic [19:0] v;",
       .bound = "output o = v[16:1]",
       .shown = "v[16:1]"},
      {.declared = "logic [7:0] hi, lo;",
       .bound = "output o = {hi, lo}",
       .shown = "{hi, lo}"}};
  for (const DrivenSignal& driven : kSignals) {
    for (const std::string_view kDelay : {"", "##1"}) {
      const std::string kSrc = std::format(
          "module t;\n"
          "  logic clk = 0;\n"
          "  {0}\n"
          "  logic [7:0] a = 8'hff, b = 8'h01;\n"
          "  logic signed [7:0] n = -8'sd1;\n"
          "  logic [19:0] w = 20'h9abcd;\n"
          "  clocking cb @(posedge clk); {1}; endclocking\n"
          "  initial repeat (40) #5 clk = ~clk;\n"
          "  task show(); @(cb); #1 $write(\"%h \", {2}); @(cb); endtask\n"
          "  initial begin\n"
          "    @(cb);\n"
          "    cb.o <= {3} a + b; show();\n"
          "    cb.o <= {3} '1; show();\n"
          "    cb.o <= {3} 'x; show();\n"
          "    cb.o <= {3} 'z; show();\n"
          "    cb.o <= {3} '0; show();\n"
          "    cb.o <= {3} n; show();\n"
          "    cb.o <= {3} a; show();\n"
          "    cb.o <= {3} w; show();\n"
          "  end\n"
          "endmodule\n",
          driven.declared, driven.bound, driven.shown, kDelay);
      SimFixture f;
      EXPECT_EQ(RunCapture(kSrc, f), "0100 ffff xxxx zzzz 0000 ffff 00ff abcd ")
          << kSrc;
      EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
    }
  }
}

TEST(SyncDriveSim, ADriveOfASelectIsSizedAndExtendedAsThatSelectIs) {
  constexpr DrivenSignal kSignals[] = {
      {.declared = "logic [15:0] o;", .bound = "output o", .shown = "o"},
      {.declared = "struct { logic [3:0] g; logic [15:0] f; } s;",
       .bound = "output o = s.f",
       .shown = "s.f"}};
  for (const DrivenSignal& driven : kSignals) {
    for (const std::string_view kSelect : {"[12:4]", "[i +: 9]", "[12 -: 9]"}) {
      for (const std::string_view kDelay : {"", "##1"}) {
        const std::string kSrc = std::format(
            "module t;\n"
            "  logic clk = 0;\n"
            "  {0}\n"
            "  logic [7:0] a = 8'hff, b = 8'h01;\n"
            "  logic signed [7:0] n = -8'sd1;\n"
            "  clocking cb @(posedge clk); {1}; endclocking\n"
            "  initial repeat (40) #5 clk = ~clk;\n"
            "  task show(); @(cb); #1 $write(\"%h \", {2}); @(cb); endtask\n"
            "  initial begin\n"
            "    static int i = 4;\n"
            "    {2} = 0;\n"
            "    @(cb);\n"
            "    cb.o{4} <= {3} a + b; show();\n"
            "    cb.o{4} <= {3} '1; show();\n"
            "    cb.o{4} <= {3} a; show();\n"
            "    cb.o{4} <= {3} n; show();\n"
            "    cb.o{4} <= {3} '0; show();\n"
            "  end\n"
            "endmodule\n",
            driven.declared, driven.bound, driven.shown, kDelay, kSelect);
        SimFixture f;
        EXPECT_EQ(RunCapture(kSrc, f), "1000 1ff0 0ff0 1ff0 0000 ") << kSrc;
        EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
      }
    }
  }
}

TEST(SyncDriveSim, ADriveOfAWideSignalFillsEveryWord) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic [99:0] o;\n"
                       "  logic [63:0] p = '1;\n"
                       "  logic signed [7:0] n = -8'sd1;\n"
                       "  clocking cb @(posedge clk); output o; endclocking\n"
                       "  task show();\n"
                       "    #1 clk = 1; #1 $display(\"%h\", o); clk = 0;\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    cb.o <= p + 1'b1; show();\n"
                       "    cb.o <= n; show();\n"
                       "    cb.o <= 'x; show();\n"
                       "    cb.o <= p; show();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0000000010000000000000000\n"
            "fffffffffffffffffffffffff\n"
            "xxxxxxxxxxxxxxxxxxxxxxxxx\n"
            "000000000ffffffffffffffff\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, ADrivenPatternTakesTheTypeOfTheSignal) {
  constexpr DrivenSignal kSignals[] = {
      {.declared = "st s;", .bound = "output s", .shown = "s"},
      {.declared = "struct { logic g; st s; } u;",
       .bound = "output s = u.s",
       .shown = "u.s"}};
  for (const DrivenSignal& driven : kSignals) {
    const std::string kSrc = std::format(
        "module t;\n"
        "  typedef struct {{ int a; byte b; }} st;\n"
        "  logic clk = 0;\n"
        "  {0}\n"
        "  st other = '{{7, 8}};\n"
        "  logic [1:0][3:0] m;\n"
        "  clocking cb @(posedge clk); {1}; output m; endclocking\n"
        "  task show();\n"
        "    #1 clk = 1;\n"
        "    #1 $write(\"%0d %0d %h,\", {2}.a, {2}.b, m);\n"
        "    clk = 0;\n"
        "  endtask\n"
        "  initial begin\n"
        "    cb.s <= '{{1, -2}}; cb.m <= '{{1, 2}}; show();\n"
        "    cb.s <= '{{b: 3, a: 4}}; cb.m <= '{{2{{4'h3}}}}; show();\n"
        "    cb.s <= '{{default: 5}}; show();\n"
        "    cb.s <= other; show();\n"
        "  end\n"
        "endmodule\n",
        driven.declared, driven.bound, driven.shown);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), "1 -2 12,4 3 33,5 5 33,7 8 33,") << kSrc;
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
  }
}

TEST(SyncDriveSim, ADrivenStreamIsAlignedToTheLeftOfTheSignal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic [15:0] o;\n"
                       "  logic [7:0] a = 8'h4f;\n"
                       "  clocking cb @(posedge clk); output o; endclocking\n"
                       "  task show();\n"
                       "    #1 clk = 1; #1 $write(\"%h \", o); clk = 0;\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    cb.o <= {>>{a}}; show();\n"
                       "    cb.o <= {<<{a}}; show();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4f00 f200 ");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, ANameOfTheDrivingMethodLeavesTheSizeOfTheSignal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface I(input logic clk);\n"
                       "  logic [15:0] o;\n"
                       "  clocking cb @(posedge clk); output o; endclocking\n"
                       "endinterface\n"
                       "class D;\n"
                       "  virtual I v;\n"
                       "  bit [3:0] o;\n"
                       "  task beside_a_property(byte unsigned a, b);\n"
                       "    v.cb.o <= a + b;\n"
                       "  endtask\n"
                       "  task beside_a_local(byte unsigned a, b);\n"
                       "    bit [3:0] o;\n"
                       "    v.cb.o <= a + b;\n"
                       "  endtask\n"
                       "endclass\n"
                       "module t;\n"
                       "  logic clk = 0;\n"
                       "  I i(clk);\n"
                       "  D d = new;\n"
                       "  task show();\n"
                       "    #1 clk = 1; #1 $write(\"%h \", i.o); clk = 0;\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    d.v = i;\n"
                       "    d.beside_a_property(8'hff, 8'h01); show();\n"
                       "    d.beside_a_local(8'hff, 8'h02); show();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0100 0101 ");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, ADriveBehindAVirtualInterfaceFillsAndExtendsToTheSignal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface I(input logic clk);\n"
                       "  logic [15:0] o;\n"
                       "  clocking cb @(posedge clk); output o; endclocking\n"
                       "endinterface\n"
                       "module t;\n"
                       "  logic clk = 0;\n"
                       "  I i(clk);\n"
                       "  virtual I v = i;\n"
                       "  byte n = -2;\n"
                       "  byte unsigned u = 8'hfe;\n"
                       "  task show();\n"
                       "    #1 clk = 1; #1 $write(\"%h \", i.o); clk = 0;\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    v.cb.o <= '1; show();\n"
                       "    v.cb.o <= '0; show();\n"
                       "    v.cb.o <= 'x; show();\n"
                       "    v.cb.o <= 'z; show();\n"
                       "    v.cb.o <= n; show();\n"
                       "    v.cb.o <= u; show();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "ffff 0000 xxxx zzzz fffe 00fe ");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, AnInstanceNamedAsAnotherModulesBlockIsNoClockingBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf; logic [7:0] o = 0; endmodule\n"
                       "module mid;\n"
                       "  leaf cb();\n"
                       "  initial begin\n"
                       "    cb.o <= 5;\n"
                       "    cb.o[7] <= 1'b1;\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic clk = 0;\n"
                       "  logic [7:0] o = 0;\n"
                       "  clocking cb @(posedge clk); output o; endclocking\n"
                       "  mid m();\n"
                       "  initial begin\n"
                       "    #1 clk = 1;\n"
                       "    #1 $display(\"%h %h\", m.cb.o, o);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "85 00\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SyncDriveSim, AProcessWokenByADriveFindsTheNamesOfItsOwnInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module src;\n"
                       "  logic clk = 0, o = 0;\n"
                       "  logic [1:0] v = 0;\n"
                       "  struct packed { logic g, f; } s = 0;\n"
                       "  int mine = 1;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    output o, e = v, m = s.f;\n"
                       "  endclocking\n"
                       "  initial begin\n"
                       "    cb.o <= 1; cb.e[0] <= 1; cb.m <= 1;\n"
                       "    #5 clk = 1;\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  src u();\n"
                       "  int mine = 2, on_whole, on_select, on_member;\n"
                       "  initial begin @(posedge u.o) on_whole = mine; end\n"
                       "  initial begin @(posedge u.v) on_select = mine; end\n"
                       "  initial begin @(posedge u.s) on_member = mine; end\n"
                       "  initial #6 $display(\"%0d %0d %0d\", on_whole,\n"
                       "                      on_select, on_member);\n"
                       "endmodule\n",
                       f),
            "2 2 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
