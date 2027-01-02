#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_designs_printing.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(PortConnectionRulesSimulation, InputPortPropagatesSourceValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] src;\n"
      "  logic [7:0] result;\n"
      "  initial src = 8'hA5;\n"
      "  child u(.a(src), .b(result));\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xA5u);
}

TEST(PortConnectionRulesSimulation,
     InoutPortConductsValueToParentUndiminished) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(inout wire [7:0] pad);\n"
      "  assign pad = 8'h3C;\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] bus;\n"
      "  child u(.pad(bus));\n"
      "endmodule\n",
      f, "bus");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x3Cu);
}

TEST(PortConnectionRulesSimulation, ExpressionSourceOnInputPortDrivesSink) {
  EXPECT_EQ(
      RunAndGet("module child(input logic [7:0] a, output logic [7:0] b);\n"
                "  assign b = a;\n"
                "endmodule\n"
                "module top;\n"
                "  logic [7:0] p;\n"
                "  logic [7:0] q;\n"
                "  logic [7:0] result;\n"
                "  child u(.a(p | q), .b(result));\n"
                "  initial begin p = 8'hF0; q = 8'h0F; end\n"
                "endmodule\n",
                "result"),
      0xFFu);
}

TEST(PortConnectionRulesSimulation,
     AssignmentCompatibleWidthConversionPropagates) {
  EXPECT_EQ(
      RunAndGet("module child(input logic [7:0] a, output logic [7:0] b);\n"
                "  assign b = a;\n"
                "endmodule\n"
                "module top;\n"
                "  logic [3:0] narrow;\n"
                "  logic [7:0] result;\n"
                "  child u(.a(narrow), .b(result));\n"
                "  initial narrow = 4'hA;\n"
                "endmodule\n",
                "result"),
      0x0Au);
}

TEST(PortConnectionRulesSimulation, OutputPortConnectionDrivesParentSink) {
  EXPECT_EQ(RunAndGet("module child(output logic [7:0] y);\n"
                      "  assign y = 8'h5A;\n"
                      "endmodule\n"
                      "module top;\n"
                      "  logic [7:0] result;\n"
                      "  child u(.y(result));\n"
                      "endmodule\n",
                      "result"),
            0x5Au);
}

TEST(PortConnectionRulesSimulation,
     ContinuousAssignSourceFlowsThroughInputPort) {
  EXPECT_EQ(
      RunAndGet("module child(input logic [7:0] a, output logic [7:0] b);\n"
                "  assign b = a;\n"
                "endmodule\n"
                "module top;\n"
                "  logic [7:0] base;\n"
                "  logic [7:0] feed;\n"
                "  logic [7:0] result;\n"
                "  assign feed = base ^ 8'hFF;\n"
                "  child u(.a(feed), .b(result));\n"
                "  initial base = 8'h0F;\n"
                "endmodule\n",
                "result"),
      0xF0u);
}

TEST(PortConnectionRulesSimulation, TwoStateSourcePropagatesThroughInputPort) {
  EXPECT_EQ(
      RunAndGet("module child(input logic [7:0] a, output logic [7:0] b);\n"
                "  assign b = a;\n"
                "endmodule\n"
                "module top;\n"
                "  bit [7:0] two_state;\n"
                "  logic [7:0] result;\n"
                "  child u(.a(two_state), .b(result));\n"
                "  initial two_state = 8'hC3;\n"
                "endmodule\n",
                "result"),
      0xC3u);
}

TEST(PortConnectionRulesSimulation, ParameterValueSourceDrivesInputPort) {
  EXPECT_EQ(
      RunAndGet("module child(input logic [7:0] a, output logic [7:0] b);\n"
                "  assign b = a;\n"
                "endmodule\n"
                "module top;\n"
                "  parameter logic [7:0] P = 8'h77;\n"
                "  logic [7:0] result;\n"
                "  child u(.a(P), .b(result));\n"
                "endmodule\n",
                "result"),
      0x77u);
}

TEST(PortConnectionRulesSimulation,
     PortsConnectedToInterfaceMembersFollowThem) {
  SimFixture f;
  auto out = RunCapture(
      "module gen(input clk, output reg o);\n"
      "  initial o = 0;\n"
      "  always @(posedge clk) o <= 1;\n"
      "endmodule\n"
      "interface gi(output bit clk, input o);\n"
      "endinterface\n"
      "module t;\n"
      "  gi dif();\n"
      "  gen dut(.clk(dif.clk), .o(dif.o));\n"
      "  initial begin\n"
      "    dif.clk = 0;\n"
      "    #10 dif.clk = 1;\n"
      "    #10 $display(\"%b %b %b\", dut.clk, dut.o, dif.o);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1 1\n");
}

TEST(PortConnectionKindsRun, AnEventCrossesAnInputVarAndARefPort) {
  for (const char* port : {"input var event e", "ref event e"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string("module c(") + port +
                             ");\n"
                             "  initial begin @e; $display(\"got %0t\", "
                             "$time); end\n"
                             "endmodule\n"
                             "module t;\n  event e;\n  c u(e);\n"
                             "  initial #2 ->e;\nendmodule\n",
                         f),
              "got 2\n")
        << port;
  }
}

TEST(PortConnectionKindsRun, DISABLED_AWildcardImportedVariableConnectsByName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n  logic [3:0] wc = 4'd7;\nendpackage\n"
                       "module c(input [3:0] a);\n"
                       "  initial #1 $display(\"%0d\", a);\n"
                       "endmodule\n"
                       "module t;\n  import p::*;\n  c u(.a(wc));\nendmodule\n",
                       f),
            "7\n");
}

TEST(PortConnectionKindsRun,
     DISABLED_AnExplicitlyImportedVariableConnectsByName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n  logic [3:0] wc = 4'd7;\nendpackage\n"
                 "module c(input [3:0] a);\n"
                 "  initial #1 $display(\"%0d\", a);\n"
                 "endmodule\n"
                 "module t;\n  import p::wc;\n  c u(.a(wc));\nendmodule\n",
                 f),
      "7\n");
}

TEST(InoutStrengthRun, AWeakDriverInsideReadsWeakOutside) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c(inout w);\n"
                       "  assign (weak0, weak1) w = 1'b1;\n"
                       "endmodule\n"
                       "module t;\n  wire w;\n  c u(w);\n"
                       "  initial #1 $display(\"%v\", w);\nendmodule\n",
                       f),
            "We1\n");
}

TEST(InoutStrengthRun, AStrongDriverOutsideBeatsAWeakDriverInside) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c(inout w);\n"
                       "  assign (weak0, weak1) w = 1'b1;\n"
                       "endmodule\n"
                       "module t;\n  wire w;\n  c u(w);\n  assign w = 1'b0;\n"
                       "  initial #1 $display(\"%v %b\", w, w);\nendmodule\n",
                       f),
            "St0 0\n");
}

TEST(NettypePortRun, MatchingNettypesResolveDriversOnBothSidesTogether) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package q;\n"
                 "  function automatic logic [3:0] rsum(input logic "
                 "[3:0] d[]);\n"
                 "    rsum = 0;\n"
                 "    foreach (d[i]) rsum += d[i];\n"
                 "  endfunction\n"
                 "endpackage\n"
                 "import q::*;\n"
                 "nettype logic [3:0] snet with rsum;\n"
                 "module c(inout snet p);\n  assign p = 4'd2;\nendmodule\n"
                 "module t;\n  snet w;\n  assign w = 4'd3;\n  c u(w);\n"
                 "  initial #1 $display(\"%0d\", w);\nendmodule\n",
                 f),
      "5\n");
}

TEST(PortConnectionKindsRun, AScopedPackageVariableConnectsByName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n  logic [3:0] wc = 4'd7;\nendpackage\n"
                       "module c(input [3:0] a);\n"
                       "  initial #1 $display(\"%0d\", a);\n"
                       "endmodule\n"
                       "module t;\n  c u(.a(p::wc));\nendmodule\n",
                       f),
            "7\n");
}

TEST(PortConnectionKindsRun, DISABLED_AnImportedVariableConnectsByPosition) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n  logic [3:0] wc = 4'd7;\nendpackage\n"
                       "module c(input [3:0] a);\n"
                       "  initial #1 $display(\"%0d\", a);\n"
                       "endmodule\n"
                       "module t;\n  import p::wc;\n  c u(wc);\nendmodule\n",
                       f),
            "7\n");
}

std::string InoutWidthRun(const std::string& child, const std::string& actual,
                          SimFixture& f) {
  return RunCapture(
      child + "module t;\n  wire " + actual + " w;\n  c u(w);\nendmodule\n", f);
}

TEST(InoutPortWidthRun, DISABLED_AnAnsiInoutKeepsItsDeclaredWidth) {
  for (const char* actual : {"[9:0]", "[1:0]"}) {
    SimFixture f;
    EXPECT_EQ(InoutWidthRun("module c(inout [3:0] a);\n"
                            "  initial $display(\"%0d\", $bits(a));\n"
                            "endmodule\n",
                            actual, f),
              "4\n")
        << actual;
  }
}

TEST(InoutPortWidthRun, DISABLED_ANonAnsiInoutKeepsItsDeclaredWidth) {
  for (const char* actual : {"[9:0]", "[1:0]"}) {
    SimFixture f;
    EXPECT_EQ(InoutWidthRun("module c(a);\n  inout [3:0] a;\n"
                            "  initial $display(\"%0d\", $bits(a));\n"
                            "endmodule\n",
                            actual, f),
              "4\n")
        << actual;
  }
}

TEST(InoutPortWidthRun, DISABLED_AnExplicitNetInoutKeepsItsDeclaredWidth) {
  SimFixture f;
  EXPECT_EQ(InoutWidthRun("module c(inout wire [3:0] a);\n"
                          "  initial $display(\"%0d\", $bits(a));\n"
                          "endmodule\n",
                          "[9:0]", f),
            "4\n");
}

TEST(InoutPortWidthRun, DISABLED_InterfaceAndProgramInoutsKeepTheirWidth) {
  for (const char* child :
       {"interface c(inout [3:0] a);\n"
        "  initial $display(\"%0d\", $bits(a));\nendinterface\n",
        "program c(inout [3:0] a);\n"
        "  initial $display(\"%0d\", $bits(a));\nendprogram\n"}) {
    SimFixture f;
    EXPECT_EQ(InoutWidthRun(child, "[9:0]", f), "4\n") << child;
  }
}

TEST(InoutPortWidthRun, DISABLED_ANarrowPortDrivesOnlyTheLowBitsOfAWideActual) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c(inout [3:0] a);\n  assign a = 4'hF;\n"
                       "endmodule\n"
                       "module t;\n  wire [9:0] w;\n  c u(w);\n"
                       "  initial #1 $display(\"%b\", w);\nendmodule\n",
                       f),
            "zzzzzz1111\n");
}

TEST(InoutPortWidthRun, AValueOnTheActualsLowBitsReachesThePort) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c(inout [3:0] a);\n"
                       "  initial #1 $display(\"%b\", a[3:0]);\n"
                       "endmodule\n"
                       "module t;\n  wire [9:0] w;\n  assign w = 10'h3A5;\n"
                       "  c u(w);\nendmodule\n",
                       f),
            "0101\n");
}

TEST(InoutPortWidthRun, AnInoutOfTheActualsWidthKeepsThatWidth) {
  SimFixture f;
  EXPECT_EQ(InoutWidthRun("module c(inout [3:0] a);\n"
                          "  initial $display(\"%0d\", $bits(a));\n"
                          "endmodule\n",
                          "[3:0]", f),
            "4\n");
}

TEST(PortConnectionRulesSimulation,
     AConnectionIsEvaluatedInTheWidthOfAnElementBehindThePort) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(input .E(arr[1]));\n"
                       "  logic [7:0] arr [2];\n"
                       "endmodule\n"
                       "module t;\n"
                       "  logic [3:0] x = 8, y = 8;\n"
                       "  m u(.E(x + y));\n"
                       "  initial #1 $display(\"%0d\", u.arr[1]);\n"
                       "endmodule\n",
                       f),
            "16\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypePortRun, AnExplicitConnectionJoinsANettypeToItsDataType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype int ni;
nettype real nr;
module c(input ni n);
  initial #1 $display("%0d", n);
endmodule
module d(input nr r);
  initial #2 $display("%.1f", r);
endmodule
module e(input var int n);
  initial #3 $display("%0d", n);
endmodule
module f(input var real r);
  initial #4 $display("%.1f", r);
endmodule
module t;
  int a = 3;
  real b = 2.5;
  ni p;
  nr q;
  assign p = 3;
  assign q = 2.5;
  c u(.n(a));
  d v(.r(b));
  e w(.n(p));
  f x(.r(q));
endmodule
)",
                       f),
            "3\n2.5\n3\n2.5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypePortRun, AVariableOfItsDataTypeIsConnectedByName) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype int ni;
nettype real nr;
module c(input ni n);
  initial #1 $display("%0d", n);
endmodule
module d(input nr r);
  initial #2 $display("%.1f", r);
endmodule
module t;
  int n = 3;
  real r = 2.5;
  c u(.*);
  d v(.r);
endmodule
)",
                       f),
            "3\n2.5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypePortRun, ANetOfANettypeIsConnectedByName) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype int ni;
nettype real nr;
module c(input ni n);
  initial #1 $display("%0d", n);
endmodule
module d(input nr r);
  initial #2 $display("%.1f", r);
endmodule
module e(input var int n);
  initial #3 $display("%0d", n);
endmodule
module t;
  ni n;
  nr r;
  assign n = 3;
  assign r = 2.5;
  c u(.*);
  d v(.r);
  e w(.*);
endmodule
)",
                       f),
            "3\n2.5\n3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypePortRun, AnOutputDrivesAVariableOfItsDataType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype real nr;
nettype shortreal ns;
nettype int ni;
module c(output nr a, output ns b, output ni d);
  assign a = 1.5;
  assign b = 2.5;
  assign d = -7;
endmodule
module t;
  real a;
  shortreal b;
  int d;
  c u(a, b, d);
  initial #1 $display("%.1f %.1f %0d", a, b, d);
endmodule
)",
                       f),
            "1.5 2.5 -7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypePortRun, AShortrealNettypeTakesAndDrivesAShortreal) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype shortreal ns;
module c(input ns a);
  initial #1 $display("%.1f", a);
endmodule
module d(input var shortreal b);
  initial #2 $display("%.1f", b);
endmodule
module t;
  shortreal a = 2.5;
  ns b;
  assign b = 1.5;
  c u(a);
  d v(b);
endmodule
)",
                       f),
            "2.5\n1.5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypePortRun, APortOfANettypeIsPassedOn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype int ni;
module c(input ni n);
  initial #1 $display("%0d", n);
endmodule
module d(input var int k);
  initial #2 $display("%0d", k);
endmodule
module mid(input ni n, input ni k);
  c u(.*);
  d v(.k);
endmodule
module t;
  ni a, b;
  assign a = 3;
  assign b = -3;
  mid m(a, b);
endmodule
)",
                       f),
            "3\n-3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypeBehindAnExplicitPort, JoinsANetOfThatNettype) {
  ExpectEachPrints({
      {R"(nettype logic bit_net;
module mid(.w(x));
  inout bit_net x;
  assign x = 1;
endmodule
module t;
  bit_net p;
  mid m(.w(p));
  initial #1 $display("%b %b", m.x, p);
endmodule
)",
       "1 1\n"},
      {R"(nettype logic bit_net;
module mid(inout .w(x));
  bit_net x;
  assign x = 1;
endmodule
module t;
  bit_net p;
  mid m(.w(p));
  initial #1 $display("%b %b", m.x, p);
endmodule
)",
       "1 1\n"},
  });
}

TEST(InoutConnectedToAPartOfANet, IsJoinedToIt) {
  ExpectEachPrints({
      {R"(module mid(inout wire [7:0] w);
endmodule
module t;
  wire struct packed {logic [7:0] hi; logic [7:0] lo;} s;
  assign s = {8'hA5, 8'hzz};
  mid m(.w(s.hi));
  mid n(.w(s.lo));
  initial #1 $display("%h %h %h", m.w, n.w, s.hi);
endmodule
)",
       "a5 zz a5\n"},
      {R"(module mid(inout wire [7:0] w);
  assign w = 8'hA5;
endmodule
module low(inout wire [3:0] w);
  assign w = 4'h5;
endmodule
module t;
  typedef struct packed {logic [7:0] hi; logic [7:0] lo;} two;
  wire struct packed {two in; logic [7:0] rest;} s;
  wire two r;
  mid m(.w(r.lo));
  low n(.w(s.in.hi[7:4]));
  initial #1 $display("%h %h", r, s[23:20]);
endmodule
)",
       "zza5 5\n"},
      {R"(module mid(inout wire [7:0] w);
  assign w = 8'hA5;
endmodule
module t;
  wire [7:0] x [0:1];
  wire [1:0][7:0] y;
  mid m(.w(x[1]));
  mid n(.w(y[0]));
  initial #1 $display("%h %h %h", x[0], x[1], y[0]);
endmodule
)",
       "zz a5 a5\n"},
      {R"(module mid(inout wire [7:0] w);
  assign w = 8'hA5;
endmodule
module t;
  typedef struct packed {logic [7:0] hi; logic [7:0] lo;} two;
  wire two [1:0] y;
  mid m(.w(y[0].hi));
  mid n(.w(y[1].lo));
  initial #1 $display("%h %h", y[1], y[0]);
endmodule
)",
       "zza5 a5zz\n"},
      {R"(module mid(inout wire [7:0] w);
  assign w = 8'hA5;
endmodule
module holder;
  wire [7:0] n;
  wire struct packed {logic [3:0] hi; logic [3:0] lo;} s;
endmodule
module t;
  holder early();
  mid m(.w(early.n));
  mid k(.w({late.n[3:0], late.n[7:4]}));
  mid l(.w({first.s.lo, first.s.hi}));
  holder late(), first();
  initial #1 $display("%h %h %h", early.n, late.n, first.s.hi);
endmodule
)",
       "a5 5a 5\n"},
      {R"(module mid(inout wire [3:0] w);
  assign w = 4'b1010;
endmodule
module t;
  wire [3:0] x, y;
  mid m(.w(x[5:2]));
  mid n(.w(y[1:-2]));
  initial #1 $display("%b %b", x, y);
endmodule
)",
       "10zz zz10\n"},
  });
}

TEST(InoutStandingForParts, PassesTheBitsOfEach) {
  ExpectEachPrints({
      {R"(module mid(.w({a, b}));
  inout a, b;
  assign a = 1;
endmodule
module t;
  wire [1:0] p;
  assign p = 2'b01;
  mid m(.w(p));
  initial #1 $display("%b %b %b", p, m.b, m.a);
endmodule
)",
       "x1 1 x\n"},
      {R"(module mid(.w(x[1]), .v(x[3:2]));
  inout [3:0] x;
  assign x[1] = 1;
  assign x[0] = 0;
endmodule
module t;
  wire p;
  wire [1:0] q;
  assign q = 2'b01;
  mid m(.w(p), .v(q));
  initial #1 $display("%b %b %b", p, {q[0], q[1]}, m.x);
endmodule
)",
       "1 10 0110\n"},
      {R"(module mid(inout .w({a, b}));
  wire [1:0] a;
  wire b;
  assign a = 2'b01;
endmodule
module t;
  wire p;
  wire [1:0] q;
  assign q[0] = 1;
  mid m(.w({p, q}));
  initial #1 $display("%b %b %b %b %b", p, q, m.a[1], m.a[0], m.b);
endmodule
)",
       "0 11 0 1 1\n"},
      {R"(module mid(inout .w({a, b}));
  wire a, b;
  logic d = 0;
  assign a = d;
  initial #10 d = 1;
endmodule
module t;
  wire [1:0] p;
  logic o = 1'bz;
  assign p[0] = o;
  mid m(.w(p));
  initial begin
    #5 $write("%b%b ", p[1], m.b);
    #10 $write("%b%b ", p[1], m.b);
    o = 0;
    #1 $display("%b%b", m.a, m.b);
  end
endmodule
)",
       "0z 1z 10\n"},
      {R"(module mid(inout .w(s.hi), inout .v(s.lo));
  wire struct packed {logic [7:0] hi; logic [7:0] lo;} s;
  assign s = {8'hA5, 8'hzz};
endmodule
module t;
  wire [7:0] p, q;
  mid m(.w(p), .v(q));
  initial #1 $display("%h %h", p, q);
endmodule
)",
       "a5 zz\n"},
      {R"(module mid(inout .w(x[1]), inout .v(x[0]));
  wire x [0:1];
  assign x[1] = 1;
endmodule
module t;
  wire p, q;
  mid m(.w(p), .v(q));
  initial #1 $display("%b %b", p, q);
endmodule
)",
       "1 z\n"},
  });
}

TEST(NettypeOnAPortWithoutAName, TheSecondPortOfItsDataTypeTakesItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype logic [7:0] n8;
module mid(a[1:0], c[7:0]);
  input [1:0] a;
  input [7:0] c;
  initial #1 $display("%0d %h", a, c);
endmodule
module t;
  n8 p;
  assign p = 8'ha5;
  mid m(2'd1, p);
endmodule
)",
                       f),
            "1 a5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypeOnAnEmptyPort, AnInputOfAnAnsiHeaderLeavesTheNetsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype real nr;
module mid(input .w(), input nr v);
  initial #1 $display("%.1f", v);
endmodule
module t;
  nr p;
  assign p = 1.5;
  mid m(.w(p), .v(p));
endmodule
)",
                       f),
            "1.5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypeOnAnEmptyPort, AnInoutLeavesTheNetsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype real nr;
module mid(inout .w(), input nr v);
  initial #1 $display("%.1f", v);
endmodule
module t;
  nr p;
  assign p = 1.5;
  mid m(.w(p), .v(p));
endmodule
)",
                       f),
            "1.5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NettypeOnAnEmptyPort, AnEmptyPlaceInThePortListLeavesTheNetsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(nettype real nr;
module mid(v, );
  input nr v;
  initial #1 $display("%.1f", v);
endmodule
module t;
  nr p;
  assign p = 1.5;
  mid m(p, p);
endmodule
)",
                       f),
            "1.5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PortsOfAnInstanceInABlock, AnInoutPortIsFoundByItsPath) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(inout p);
endmodule
module t;
  if (1) begin : g
    wire w;
    mid m(w);
    assign w = 1;
  end
  assign g.m.p = 0;
  initial #1 $display("%b %b", g.w, g.m.p);
endmodule
)",
                       f),
            "x x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
