#include <gtest/gtest.h>

#include <format>
#include <string>
#include <utility>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct ShownDesign {
  const char* design;
  const char* shown;
};

void ExpectDesignsShow(const std::vector<ShownDesign>& designs) {
  for (const ShownDesign& tried : designs) {
    SimFixture f;
    EXPECT_EQ(RunCapture(tried.design, f), tried.shown) << tried.design;
    EXPECT_FALSE(f.diag.HasErrors()) << tried.design;
  }
}

TEST(BindConnectionRun, ANameTheTargetsOwnConnectionImportsIsConnected) {
  ExpectDesignsShow({
      {R"(package p;
  logic [3:0] k = 3;
endpackage
module m(input logic [3:0] k);
endmodule
module cpu;
  import p::*;
  m own(.k(k));
endmodule
module t;
  cpu c();
  initial #1 $display("%0d %0d", c.own.k, c.u.k);
endmodule
bind cpu m u(.k(k));
)",
       "3 3\n"},
      {R"(package p;
  logic [3:0] k = 3;
endpackage
module m(input logic [3:0] k = 9);
endmodule
module cpu;
  import p::*;
  m own(.k(k));
endmodule
module t;
  cpu c();
  initial #1 $display("%0d %0d", c.own.k, c.u.k);
endmodule
bind cpu m u(.*);
)",
       "3 3\n"},
  });
}

TEST(BindConnectionRun, ANameNothingDeclaresIsAnImplicitNet) {
  ExpectDesignsShow({
      {R"(module m(input logic x);
  initial #1 $display("x=%b", x);
endmodule
module t;
endmodule
bind t m u(.x(nosuch));
)",
       "x=z\n"},
      {R"(module m(input logic x);
  initial #1 $display("x=%b", x);
endmodule
module t;
endmodule
bind t m u(.x(~nosuch));
)",
       "x=x\n"},
      {R"(module m(input logic x);
endmodule
module c;
endmodule
module t;
  logic n = 1;
  c i();
  initial #1 $display("%b", i.w.x);
endmodule
bind c m w(.x(n));
)",
       "z\n"},
  });
}

TEST(BindConnectionRun, ALetOfTheTargetIsConnectedAndATypeMeasured) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module probe (input var int a, input var int b);
  initial #1 $display("%0d %0d", a, b);
endmodule
module cpu;
  typedef int ty;
  let half = 8'h21;
endmodule
bind cpu probe p (.a(half), .b($bits(ty)));
)",
                       f),
            "33 32\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BindConnectionRun, ALabelTheTargetHoldsIsConnected) {
  ExpectDesignsShow({{R"(package p;
  typedef enum {A = 1, B = 2} e_t;
endpackage
module m #(int D = 1) (input var int v);
  initial #D $display("%0d", v);
endmodule
module c;
  import p::A;
  import p::*;
  typedef enum {C = 3} own_t;
  int q = B;
endmodule
module t;
  c i();
endmodule
bind c m #(1) u(.v(A));
bind c m #(2) v(B);
bind c m #(3) w(.v(C));
)",
                      "1\n2\n3\n"}});
}

TEST(BindConnectionRun, ANameTheBindCannotSeeIsNotConnected) {
  const std::string kUnit = R"(package pk;
  int z = 2;
  int y = 3;
endpackage
package own;
  int c = 7;
  parameter int P = 8;
  typedef enum {M = 9} m_t;
endpackage
import pk::*;
import pk::y;
int d = 4;
parameter int K = 5;
typedef enum {L = 6} e_t;
module mon(input var int v);
  initial #1 $display("%0d", v);
endmodule
module cpu;
  import own::*;
endmodule
module top;
  cpu c();
endmodule
)";
  for (const auto& [kName, kHeld] :
       std::vector<std::pair<std::string, std::string>>{{"z", "2\n"},
                                                        {"y", "3\n"},
                                                        {"d", "4\n"},
                                                        {"K", "5\n"},
                                                        {"L", "6\n"},
                                                        {"c", "7\n"},
                                                        {"P", "8\n"},
                                                        {"M", "9\n"}}) {
    SimFixture f;
    const std::string kShown =
        RunCapture(std::format("{}bind cpu mon r({});\n", kUnit, kName), f);
    if (f.diag.HasErrors()) {
      EXPECT_TRUE(
          ReportedError(f.diag.Diagnostics(),
                        std::format("references undeclared signal '{}'", kName),
                        24, "23.11"));
    } else {
      EXPECT_NE(kShown, kHeld) << kName;
    }
  }
}

TEST(BindConnectionRun, DISABLED_ANameTheBindCannotSeeIsAnImplicitNet) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  logic k = 1;
endpackage
logic g = 1;
module m(input logic x);
endmodule
module c;
  import p::*;
endmodule
module t;
  c i();
  initial #1 $display("%b %b", i.u.x, i.v.x);
endmodule

bind c m u(.x(k));
bind c m v(g);
)",
                       f),
            "z z\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BoundCheckerRun, DISABLED_AFormalTakesATruePropertyOfTheTarget) {
  ExpectDesignsShow({
      {R"(module cpu;
  checker k(logic clk, property q);
    a1: assert property (@(posedge clk) q) $display("pass");
      else $display("fail");
  endchecker
  logic clk = 0, a = 1;
  property holds;
    a;
  endproperty
  initial begin
    #5 clk = 1;
    #1 $finish(0);
  end
endmodule
module t;
  cpu c();
endmodule
bind cpu k u(clk, holds);
)",
       "pass\n"},
  });
}

TEST(BindConnectionRun, ABindIntoOneElementConnectsItsNamesAlone) {
  ExpectDesignsShow({
      {R"(module m(input logic [3:0] p);
  initial #1 $display("p=%0d", p);
endmodule
module c;
  logic [3:0] p = 4;
endmodule
module t;
  c a[2]();
endmodule
bind t.a[1] m u(.*);
)",
       "p=4\n"},
      {R"(module m(output var logic o);
  assign o = 1;
endmodule
module c;
  logic o;
endmodule
module t;
  c a[2]();
  initial #1 $display("%b %b", a[0].o, a[1].o);
endmodule
bind t.a[1] m u(.o(o));
)",
       "x 1\n"},
  });
}

TEST(BindConnectionRun, AnInterfaceBoundIntoAnInterfaceReadsIt) {
  ExpectDesignsShow({
      {R"(interface m(input logic p);
  initial #1 $display("p=%b", p);
endinterface
interface ifc;
  logic p = 1;
endinterface
module t;
  ifc i();
endmodule
bind ifc m u(.*);
)",
       "p=1\n"},
  });
}

TEST(BindConnectionRun, AnInputLeftOutWithoutADefaultIsUndriven) {
  ExpectDesignsShow({
      {R"(module m(input logic p);
  initial #1 $display("p=%b", p);
endmodule
module t;
endmodule
bind t m u();
)",
       "p=z\n"},
  });
}

TEST(BindConnectionRun, AnInterfaceTheTargetHoldsIsConnected) {
  ExpectDesignsShow({
      {R"(interface ifc;
  logic r = 1;
endinterface
module m(ifc p);
  initial #1 $display("r=%b", p.r);
endmodule
module t;
  ifc p();
endmodule
bind t m u(.*);
)",
       "r=1\n"},
      {R"(interface ifc;
  logic r = 1;
endinterface
module m(ifc p);
  initial #1 $display("%b", p.r);
endmodule
module cpu(ifc q);
endmodule
module t;
  ifc i();
  cpu c(i);
endmodule
bind cpu m u(q);
)",
       "1\n"},
  });
}

TEST(BindConnectionRun, AnArrayOfTheTargetIsConnected) {
  ExpectDesignsShow({
      {R"(module m(input logic [3:0] x [2]);
  initial #1 $display("%0d %0d", x[0], x[1]);
endmodule
module t;
  logic [3:0] y [2] = '{3, 4};
endmodule
bind t m u(.x(y));
)",
       "3 4\n"},
  });
}

TEST(BindConnectionRun, EachInstanceOfTheTargetIsConnectedToItsOwn) {
  ExpectDesignsShow({
      {R"(module m(output var logic o);
  assign o = 1;
endmodule
module c;
  logic o;
endmodule
module t;
  c a();
  c b();
  initial #1 $display("%b %b", a.o, b.o);
endmodule
bind c m u(.o(o));
)",
       "1 1\n"},
      {R"(module m(input logic x);
  initial #1 $display("%m x=%b", x);
endmodule
module c;
  logic x = 1;
endmodule
module t;
  c a();
endmodule
bind t.a m u(.*);
)",
       "t.a.u x=1\n"},
  });
}

TEST(BindConnectionRun, AConnectionTakesTheTypeOfItsPort) {
  ExpectDesignsShow({
      {R"(module m #(parameter type T = logic)(input T x);
  initial #1 $display("x=%0d", x);
endmodule
module t #(parameter int W = 4);
  logic [W-1:0] x = 9;
endmodule
bind t m #(.T(logic [3:0])) u(.*);
)",
       "x=9\n"},
      {R"(module m(input logic [3:0] x);
  initial #1 $display("x=%0d", x);
endmodule
module t;
  logic [7:0] y = 8'h5a;
endmodule
bind t m u(.x(y));
)",
       "x=10\n"},
  });
}

TEST(BindConnectionRun, AConstantOfTheTargetIsConnected) {
  ExpectDesignsShow({
      {R"(module m(input logic [1:0] v);
  initial #1 $display("%0d", v);
endmodule
module cpu;
  typedef enum logic [1:0] {A, B, C} e;
endmodule
module t;
  cpu c();
endmodule
bind cpu m u(C);
)",
       "2\n"},
      {R"(module m(input logic [1:0] v);
  initial #1 $display("%0d", v);
endmodule
module cpu;
  enum logic [1:0] {A, B, C} e = B;
endmodule
module t;
  cpu c();
endmodule
bind cpu m u(C);
)",
       "2\n"},
      {R"(module m(input integer v);
  initial #1 $display("%0d", v);
endmodule
module cpu;
  specparam S = 3;
endmodule
module t;
  cpu c();
endmodule
bind cpu m u(S);
)",
       "3\n"},
  });
}

TEST(BindConnectionRun, AnImportedNameIsConnectedByItsName) {
  ExpectDesignsShow({
      {R"(package p;
  logic [3:0] k = 3;
endpackage
module m(input logic [3:0] k);
  initial #1 $display("%0d", k);
endmodule
module cpu;
  import p::k;
endmodule
module t;
  cpu c();
endmodule
bind cpu m u(.k);
)",
       "3\n"},
      {R"(package p;
  logic [3:0] k = 3;
endpackage
module m(input logic [3:0] k);
  initial #1 $display("%0d", k);
endmodule
module cpu;
  import p::*;
  wire w = k[0];
endmodule
module t;
  cpu c();
endmodule
bind cpu m u(.k);
)",
       "3\n"},
      {R"(package p;
  logic [3:0] k = 3;
endpackage
module m(input logic [3:0] k);
  initial #1 $display("%0d", k);
endmodule
module cpu;
  import p::k;
endmodule
module t;
  cpu c();
endmodule
bind cpu m u(.k(k));
)",
       "3\n"},
  });
}

TEST(BindConnectionRun, DISABLED_AnArrayOfInterfacesABindMakesIsConnected) {
  ExpectDesignsShow({
      {R"(interface ifc;
  int a;
endinterface
module user(ifc p[2]);
  initial #1 $display("%0d %0d", p[0].a, p[1].a);
endmodule
module one(ifc p);
  initial #2 $display("%0d", p.a);
endmodule
module host;
endmodule
module t;
  host h();
  initial begin
    h.ib[0].a = 1;
    h.ib[1].a = 2;
    h.s.a = 3;
  end
endmodule
bind host user u(.p(ib));
bind host ifc ib[2]();
bind host one o(.p(s));
bind host ifc s();
)",
       "1 2\n3\n"},
      {R"(interface ifc;
  int a;
endinterface
module user(ifc p[2]);
  initial #1 $display("%0d %0d", p[0].a, p[1].a);
endmodule
module one(ifc p);
  initial #2 $display("%0d", p.a);
endmodule
module host;
endmodule
module t;
  host h();
  initial begin
    h.ib[0].a = 1;
    h.ib[1].a = 2;
    h.s.a = 3;
  end
endmodule
bind host ifc ib[2]();
bind host user u(.p(ib));
bind host ifc s();
bind host one o(.p(s));
)",
       "1 2\n3\n"},
  });
}

TEST(BindConnectionRun, DISABLED_AWildcardTakesAnArrayOfInterfacesABindMakes) {
  ExpectDesignsShow({
      {R"(interface ifc;
  int a;
endinterface
module probe(ifc p[2]);
  initial begin
    p[0].a = 1;
    p[1].a = 2;
  end
  initial #1 $display("%0d %0d", p[0].a, p[1].a);
endmodule
module cpu;
endmodule
module t;
  cpu c();
  initial #2 $display("%0d %0d", c.p[0].a, c.p[1].a);
endmodule
bind cpu probe u(.*);
bind cpu ifc p[2]();
)",
       "1 2\n1 2\n"},
      {R"(interface ifc;
  int a;
endinterface
module probe(ifc p[2]);
  initial begin
    p[0].a = 1;
    p[1].a = 2;
  end
  initial #1 $display("%0d %0d", p[0].a, p[1].a);
endmodule
module cpu;
endmodule
module t;
  cpu c();
  initial #2 $display("%0d %0d", c.p[0].a, c.p[1].a);
endmodule
bind cpu ifc p[2]();
bind cpu probe u(.*);
)",
       "1 2\n1 2\n"},
  });
}

TEST(BindConnectionRun, DISABLED_AVectorIsSplitOverABoundArray) {
  ExpectDesignsShow({
      {R"(module probe(input logic x);
endmodule
module cpu;
  logic [1:0] v = 2'b10;
endmodule
module t;
  cpu c();
  initial #1 $display("%b %b", c.u[1].x, c.u[0].x);
endmodule
bind cpu probe u[1:0](.x(v));
)",
       "1 0\n"},
  });
}

TEST(BindBesideAnExplicitPort, ThePortsOutsideNameIsFreeInTheTarget) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module probe(input p);
  initial #1 $display("%b", p);
endmodule
module mid(.u(x));
  input x;
endmodule
module t;
  mid m(.u(1'b1));
endmodule
bind mid probe u(.p(x));
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
