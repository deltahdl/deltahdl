#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(BindInstantiation, WildcardConnectsPortsToTargetSignals) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module targetmod;\n"
                 "  logic v1 = 1;\n"
                 "  int v2 = 7;\n"
                 "  int v3 = 3;\n"
                 "endmodule\n"
                 "module mycheck #(parameter param1 = 1, param2 = 2)\n"
                 "    (input v1, input var int v2, input var int p);\n"
                 "  initial #1 $display(\"p1 %0d p2 %0d v1 %0d v2 %0d\",\n"
                 "      param1, param2, v1, v2 + p - 3);\n"
                 "endmodule\n"
                 "module top;\n"
                 "  targetmod t();\n"
                 "  bind targetmod mycheck #(.param1(4), .param2(8'h44))\n"
                 "      i_mycheck(.*, .p(v3));\n"
                 "endmodule\n",
                 f),
      "p1 4 p2 68 v1 1 v2 7\n");
}

TEST(BindInstantiation, WildcardReadsEachTargetInstanceAndPortDefaults) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module unit(input var int a);\n"
                       "  int b;\n"
                       "  initial b = a * 10;\n"
                       "endmodule\n"
                       "module probe(input var int a, input var int b,\n"
                       "             input var int c = 5);\n"
                       "  initial #1 $display(\"%0d %0d %0d\", a, b, c);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  unit c1(.a(2));\n"
                       "  unit c2(.a(3));\n"
                       "  bind unit probe pr(.*);\n"
                       "endmodule\n",
                       f),
            "2 20 5\n3 30 5\n");
}

TEST(BindInstantiation, HierarchicalNameReadsABoundInstancesVariable) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m2(input var int a);\n"
                       "  int pass;\n"
                       "  initial pass = a + 1;\n"
                       "endmodule\n"
                       "module sub(input var int x);\n"
                       "endmodule\n"
                       "bind sub m2 c(.a(x));\n"
                       "module top;\n"
                       "  sub s1(2);\n"
                       "  sub s2(3);\n"
                       "  initial #1 $display(\"%0d %0d\", s1.c.pass, "
                       "s2.c.pass);\n"
                       "endmodule\n",
                       f),
            "3 4\n");
}

TEST(BindInstantiation, TargetInstanceListBindsTheListedInstanceAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m2(input var int a);\n"
                       "  initial $display(\"%0d\", a + 1);\n"
                       "endmodule\n"
                       "module sub(input var int x);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  sub s1(2);\n"
                       "  sub s2(3);\n"
                       "  bind sub: s2 m2 c(.a(x));\n"
                       "endmodule\n",
                       f),
            "4\n");
}

TEST(BindInstantiation, TargetsAtDifferentDepthsEachTakeTheBind) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chk(input var int v);\n"
                       "endmodule\n"
                       "module cpu #(parameter int N = 0) ();\n"
                       "  int n = N;\n"
                       "endmodule\n"
                       "module mid;\n"
                       "  cpu #(2) q();\n"
                       "endmodule\n"
                       "bind cpu chk p(n);\n"
                       "module top;\n"
                       "  cpu #(1) c();\n"
                       "  mid m();\n"
                       "  initial #1 $display(\"%0d %0d\", c.p.v, m.q.p.v);\n"
                       "endmodule\n",
                       f),
            "1 2\n");
}

TEST(BindInstantiation, AParameterOfTheTargetIsAnActual) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chk(input var int v);\n"
                       "  initial #1 $display(\"%0d\", v);\n"
                       "endmodule\n"
                       "module cpu #(parameter int N = 0) ();\n"
                       "endmodule\n"
                       "module top;\n"
                       "  localparam int N = 9;\n"
                       "  cpu #(4) c();\n"
                       "  bind cpu chk p(N);\n"
                       "endmodule\n",
                       f),
            "4\n");
}

TEST(BindInstantiation, AnInterfaceInstanceOfTheTargetIsAnActual) {
  SimFixture f;
  EXPECT_EQ(RunCapture("bind t one u(s);\n"
                       "interface ifc; int a = 4; endinterface\n"
                       "module one(ifc p); initial #1 $display(\"%0d\", p.a);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  ifc s();\n"
                       "endmodule\n",
                       f),
            "4\n");
}

TEST(BindInstantiation, AnImplicitNamedConnectionReadsTheTarget) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module probe(input var int a);\n"
                       "  initial #1 $display(\"%0d\", a);\n"
                       "endmodule\n"
                       "module cpu;\n"
                       "  int a = 7;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  int a = 2;\n"
                       "  cpu c();\n"
                       "  bind cpu probe p(.a);\n"
                       "endmodule\n",
                       f),
            "7\n");
}

TEST(BindInstantiation, DISABLED_EveryInstanceOfTheInstantiationIsBound) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module probe;\n"
                       "  int k = 3;\n"
                       "endmodule\n"
                       "module cpu; endmodule\n"
                       "module top;\n"
                       "  cpu c();\n"
                       "  bind cpu probe p1(), p2();\n"
                       "  initial #1 $display(\"%0d %0d\", c.p1.k, c.p2.k);\n"
                       "endmodule\n",
                       f),
            "3 3\n");
}

TEST(BindInstantiation, DISABLED_AnInstanceArrayIsBound) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module probe;\n"
                       "  int k = 3;\n"
                       "endmodule\n"
                       "module cpu; endmodule\n"
                       "module top;\n"
                       "  cpu c();\n"
                       "  bind cpu probe p[1:0]();\n"
                       "  initial #1 $display(\"%0d %0d\", c.p[1].k, "
                       "c.p[0].k);\n"
                       "endmodule\n",
                       f),
            "3 3\n");
}

TEST(BindInstantiation, TheTargetsObjectShadowsTheDirectivesObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module probe(input var int v);\n"
                       "  initial #1 $display(\"%0d\", v);\n"
                       "endmodule\n"
                       "module cpu;\n"
                       "  int a = 5;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  int a = 2;\n"
                       "  cpu c();\n"
                       "  bind cpu probe p(a);\n"
                       "endmodule\n",
                       f),
            "5\n");
}

TEST(BindInstantiation, AnExpressionActualReadsTheTarget) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module probe(input var int x, input var int y,\n"
                       "             input var int z);\n"
                       "  initial #1 $display(\"%0d %0d %0d\", x, y, z);\n"
                       "endmodule\n"
                       "module cpu;\n"
                       "  int a = 1;\n"
                       "  int b = 2;\n"
                       "  function int f(int i); return i + 3; endfunction\n"
                       "endmodule\n"
                       "module top;\n"
                       "  int a = 10;\n"
                       "  int b = 20;\n"
                       "  int v4 = 9;\n"
                       "  function int f(int i); return i + 30; endfunction\n"
                       "  cpu c();\n"
                       "  bind cpu probe p(a + b, f(1), top.v4);\n"
                       "endmodule\n",
                       f),
            "3 4 9\n");
}

TEST(BindInstantiation, DISABLED_ATypeBothScopesSeeOverridesATypeParameter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  typedef logic [11:0] t12;\n"
                       "endpackage\n"
                       "module chk #(parameter type T = int) ();\n"
                       "  initial $display(\"%0d\", $bits(T));\n"
                       "endmodule\n"
                       "module cpu;\n"
                       "  import pk::t12;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  import pk::t12;\n"
                       "  cpu c();\n"
                       "  bind cpu chk #(.T(t12)) u();\n"
                       "endmodule\n",
                       f),
            "12\n");
}

TEST(BindInstantiation, DISABLED_ADefparamReachesInsideTheBoundHierarchy) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf #(parameter W = 1) ();\n"
                       "endmodule\n"
                       "module probe;\n"
                       "  leaf l();\n"
                       "  leaf l2();\n"
                       "  defparam l.W = 5;\n"
                       "  defparam top.c.p.l2.W = 6;\n"
                       "endmodule\n"
                       "module c_t;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  c_t c();\n"
                       "  bind c_t probe p();\n"
                       "  initial #1 $display(\"%0d %0d\", c.p.l.W, "
                       "c.p.l2.W);\n"
                       "endmodule\n",
                       f),
            "5 6\n");
}

TEST(BindInstantiation, AModuleNestedInTheBoundOneIsInstantiatedInEachBind) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module probe(input var int a);\n"
                       "  int seen;\n"
                       "  module inner;\n"
                       "    initial #1 seen = a + 1;\n"
                       "  endmodule\n"
                       "endmodule\n"
                       "module sub(input var int x);\n"
                       "endmodule\n"
                       "bind sub probe p(.a(x));\n"
                       "module top;\n"
                       "  sub s1(2);\n"
                       "  sub s2(5);\n"
                       "  initial #2 $display(\"%0d %0d\", s1.p.seen, "
                       "s2.p.seen);\n"
                       "endmodule\n",
                       f),
            "3 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct BoundRun {
  const char* bound;
  const char* target;
  const char* bind;
  const char* shown;
};

void ExpectBoundRuns(const std::vector<BoundRun>& runs) {
  for (const BoundRun& run : runs) {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string(run.bound) + "\n" + run.target +
                             "\nmodule top; cpu c(); endmodule\n" + run.bind,
                         f),
              run.shown)
        << run.target << "\n"
        << run.bind;
    EXPECT_FALSE(f.diag.HasErrors()) << run.bind;
  }
}

TEST(BindConnectionRun, AnInputLeftOutTakesItsDefault) {
  const char* const kProbe =
      "module probe(input var integer x = 5, input wire a,\n"
      "             input wire z = 1, input var integer w = 6);\n"
      "  initial #1 $display(\"%0d %b %b %0d\", x, a, z, w);\n"
      "endmodule";
  const char* const kCpu = "module cpu; wire a = 1; endmodule";
  ExpectBoundRuns({
      {kProbe, kCpu, "bind cpu probe p(.a(a));", "5 1 1 6\n"},
      {kProbe, kCpu, "bind cpu probe p(, a);", "5 1 1 6\n"},
      {kProbe, kCpu, "bind cpu probe p(7, a, , 8);", "7 1 1 8\n"},
      {kProbe, kCpu, "bind cpu probe p(.a(a), .z(), .w());", "5 1 z x\n"},
  });
}

TEST(BindConnectionRun, APortWithAnExpressionReachesWhatItNames) {
  const char* const kCpu =
      "module cpu; wire a = 1; wire [1:0] n = 2; wire b;\n"
      "  initial #2 $display(\"%b\", b);\n"
      "endmodule";
  ExpectBoundRuns({
      {"module probe(.p(q), .o(r)); input q; output r; assign r = ~q;\n"
       "  initial #1 $display(\"%b\", q);\n"
       "endmodule",
       kCpu, "bind cpu probe u(.p(a), .o(b));", "1\n0\n"},
      {"module probe(input .p(q), output .o(r)); wire q; wire r;\n"
       "  assign r = ~q;\n"
       "  initial #1 $display(\"%b\", q);\n"
       "endmodule",
       kCpu, "bind cpu probe u(a, b);", "1\n0\n"},
      {"module probe(.p({q, r}), .o(s)); input q, r; output s;\n"
       "  assign s = r;\n"
       "  initial #1 $display(\"%b%b\", q, r);\n"
       "endmodule",
       kCpu, "bind cpu probe u(.p(n), .o(b));", "10\n0\n"},
  });
}

TEST(BindConnectionRun, AWildcardTakesWhatTheTargetDeclaresOrImports) {
  const char* const kProbe =
      "package pk; logic [3:0] k = 3; endpackage\n"
      "module probe(input logic [3:0] k = 9);\n"
      "  initial #1 $display(\"%0d\", k);\n"
      "endmodule";
  ExpectBoundRuns({
      {kProbe, "module cpu; localparam logic [3:0] k = 4; endmodule",
       "bind cpu probe p(.*);", "4\n"},
      {kProbe, "module cpu; import pk::k; endmodule", "bind cpu probe p(.*);",
       "3\n"},
      {kProbe, "module cpu; import pk::*; wire w = k[0]; endmodule",
       "bind cpu probe p(.*);", "3\n"},
      {kProbe, "module cpu; import pk::*; endmodule", "bind cpu probe p(.*);",
       "9\n"},
  });
}

TEST(BindConnectionRun, AnInstanceALaterBindMakesIsConnected) {
  const char* const kProbe =
      "interface ifc; logic r = 1; endinterface\n"
      "module probe(ifc p); initial #1 $display(\"%b\", p.r); endmodule";
  ExpectBoundRuns({
      {kProbe, "module cpu; endmodule",
       "bind cpu probe u(.*); bind cpu ifc p();", "1\n"},
      {kProbe, "module cpu; endmodule",
       "bind cpu ifc p(); bind cpu probe u(.*);", "1\n"},
  });
}

TEST(BindConnectionRun, AnInoutTakesTheDominatingNetType) {
  ExpectBoundRuns({
      {"module probe(inout wand w); assign w = 1; endmodule",
       "module cpu; wire w; assign w = 0; initial #1 $display(\"%b\", w);\n"
       "endmodule",
       "bind cpu probe u(.w(w));", "0\n"},
  });
}

TEST(BoundCheckerRun, ACheckerTheTargetDeclaresIsBound) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  checker c(logic clk, logic v); a1: assert property (@(posedge clk) v) $display("pass"); else $display("fail"); endchecker
  logic clk = 0, a = 1; initial begin #5 clk = 1; #1 $finish(0); end endmodule
bind t c u(.clk(clk), .v(a));
)",
                       f),
            "pass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, ACheckerTheTargetImportsIsBound) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  checker c(logic clk, logic v); a1: assert property (@(posedge clk) v) $display("pass"); else $display("fail"); endchecker
endpackage
module t; import p::c; logic clk = 0, a = 1; initial begin #5 clk = 1; #1 $finish(0); end endmodule
bind t c u(.clk(clk), .v(a));
)",
                       f),
            "pass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, AModuleTheTargetDeclaresIsBound) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  logic a = 1;
  module n #(parameter string S = "bound")(input logic v);
    initial begin
      #1;
      if (S == "bound") #1;
      $display("%s %b", S, v);
    end
  endmodule
  n #("own") i(a);
endmodule
bind t n u(a);
)",
                       f),
            "own 1\nbound 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, AWildcardCandidateTheTargetImportsIsBound) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  checker c(logic clk, logic v); a1: assert property (@(posedge clk) v) $display("pass"); else $display("fail"); endchecker
endpackage
module t;
  import p::*;
  logic clk = 0, a = 1;
  c own(.clk(clk), .v(a));
  initial begin #5 clk = 1; #1 $finish(0); end
endmodule
bind t c u(.clk(clk), .v(a));
)",
                       f),
            "pass\npass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, AWildcardCandidateDoesNotHideAModule) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  checker c(logic clk, logic v); a1: assert property (@(posedge clk) v) $display("checker"); else $display("checker"); endchecker
endpackage
module c(input logic clk, input logic v);
  always @(posedge clk) $display("module");
endmodule
module t;
  import p::*;
  logic clk = 0, a = 1;
  initial begin #5 clk = 1; #1 $finish(0); end
endmodule
bind t c u1(.clk(clk), .v(a));
bind t c u2(.clk(clk), .v(a));
)",
                       f),
            "module\nmodule\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, ALeftOutActualTakesTheFormalsDefault) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  checker c(logic clk, integer v = 7); a1: assert property (@(posedge clk) v == 7) $display("pass"); else $display("fail"); endchecker
  logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end endmodule
bind t c u(.clk(clk));
)",
                       f),
            "pass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, AProgramTakesAWildcardConnection) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          R"(program p(input logic v, input logic d = 1); initial begin #1 $display("v=%b d=%b", v, d); #10; end endprogram
module t; logic v = 1; initial #5 $finish(0); endmodule
bind t p u(.*);
)",
          f),
      "v=1 d=1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, AnEventFormalTakesTheTargetsEvent) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module cpu;
  checker k(event e, logic a); a1: assert property (@(e) a) $display("pass"); else $display("fail"); endchecker
  logic a = 1;
  event ev;
  initial begin #5 -> ev; #1 $finish(0); end
endmodule
module t; cpu c(); endmodule
bind cpu k u(ev, a);
)",
                       f),
            "pass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, DISABLED_AFormalTakesTheTargetsSequenceByName) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  checker c(logic clk, sequence s); a1: assert property (@(posedge clk) s) $display("pass"); else $display("fail"); endchecker
  logic clk = 0, a = 1; sequence s; a; endsequence initial begin #5 clk = 1; #1 $finish(0); end endmodule
bind t c u(.clk(clk), .s(s));
)",
                       f),
            "pass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, AFormalTakesTheTargetsSequenceInOrder) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module cpu;
  checker k(logic clk, sequence s); a1: assert property (@(posedge clk) s) $display("pass"); else $display("fail"); endchecker
  logic clk = 0;
  sequence s; clk; endsequence
  initial begin #5 clk = 1; #1 $finish(0); end
endmodule
module t; cpu c(); endmodule
bind cpu k u(clk, s);
)",
                       f),
            "fail\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, AFormalTakesTheTargetsProperty) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module cpu;
  checker k(logic clk, property s); a1: assert property (@(posedge clk) s) $display("pass"); else $display("fail"); endchecker
  logic clk = 0;
  property s; clk; endproperty
  initial begin #5 clk = 1; #1 $finish(0); end
endmodule
module t; cpu c(); endmodule
bind cpu k u(clk, s);
)",
                       f),
            "fail\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, AnEventFormalTakesTheTargetsClockingBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module cpu;
  checker k(event e, logic a); a1: assert property (@(e) a) $display("pass"); else $display("fail"); endchecker
  logic clk = 0, a = 1;
  clocking cb @(posedge clk); endclocking
  initial begin #5 clk = 1; #1 $finish(0); end
endmodule
module t; cpu c(); endmodule
bind cpu k u(cb, a);
)",
                       f),
            "pass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, DISABLED_ACheckerNamedWithItsPackageIsBound) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  checker c(logic clk, logic v); a1: assert property (@(posedge clk) v) $display("pass"); else $display("fail"); endchecker
endpackage
module t; logic clk = 0, a = 1; initial begin #5 clk = 1; #1 $finish(0); end endmodule
bind t p::c u(.clk(clk), .v(a));
)",
                       f),
            "pass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BindInstantiation, AModuleDeclaredAfterAnotherIsBound) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  logic a = 1;
  module other(input logic v);
    initial begin
      #1;
      $display("other %b", v);
    end
  endmodule
  module n #(parameter string S = "bound")(input logic v);
    initial begin
      #2;
      $display("%s %b", S, v);
    end
  endmodule
  other o(a);
endmodule
bind t n u(a);
)",
                       f),
            "other 1\nbound 1\n");
}

TEST(DriversOfABoundInstance, TwoOfItsNetAreResolved) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module extra;
  wire w;
endmodule
module mid;
endmodule
module t;
  mid m();
  assign m.e.w = 1;
  assign m.e.w = 0;
  initial #1 $display("%b", m.e.w);
endmodule
bind mid extra e();
)",
                       f),
            "x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DriversOfABoundInstance, TwoBehindItsGenericPortAreResolved) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(interface bus;
  wire o;
endinterface
module mid(interface b);
  assign b.o = 1;
  assign b.o = 0;
  initial #1 $display("%b", b.o);
endmodule
module t;
  bus i();
endmodule
bind t mid m(.b(i));
)",
                       f),
            "x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DriversOfABoundInstance, TwoBehindAPortOfItsTargetAreResolved) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(interface bus;
  wire o;
endinterface
module mid(interface b);
  assign b.o = 1;
  assign b.o = 0;
  initial #1 $display("%b", b.o);
endmodule
module target(bus p);
endmodule
module t;
  bus i();
  target u(i);
endmodule
bind target mid m(.b(p));
)",
                       f),
            "x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
