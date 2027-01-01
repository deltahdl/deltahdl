#include <gtest/gtest.h>

#include <string>
#include <utility>
#include <vector>

#include "fixture_simulator.h"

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

}  // namespace
