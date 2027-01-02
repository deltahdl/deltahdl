#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_designs_printing.h"

using namespace delta;

namespace {

struct PrintingDesign {
  const char* design;
  const char* printed;
};

TEST(ExplicitPortName, ABodyDeclarationOfTheOutsideNameDeclaresTheInsideOne) {
  const PrintingDesign kDesigns[] = {
      {R"(module m(.a(b), .b(a));
  input b;
  output a;
  assign a = ~b;
endmodule
module t;
  logic i = 0;
  wire o, q;
  m u(.a(i), .b(o));
  m v(i, q);
  initial begin
    #1 $display("%b %b", o, q);
    i = 1;
    #1 $display("%b %b", o, q);
  end
endmodule
)",
       "1 1\n0 0\n"},
      {R"(module m(.b(x), .c(b));
  input x;
  output b;
  assign b = ~x;
endmodule
module t;
  logic i = 0;
  wire o, q;
  m u(.b(i), .c(o));
  m v(i, q);
  initial begin
    #1 $display("%b %b", o, q);
    i = 1;
    #1 $display("%b %b", o, q);
  end
endmodule
)",
       "1 1\n0 0\n"},
      {R"(module m(.p(a), .a(x));
  input a;
  input x;
  initial #1 $display("%b %b", a, x);
endmodule
module t;
  m u(.p(1'b0), .a(1'b1));
  m v(1'b0, 1'b1);
endmodule
)",
       "0 1\n0 1\n"},
      {R"(interface m(.a(b), .b(a));
  input b;
  output a;
  assign a = ~b;
endinterface
module t;
  logic i = 0;
  wire o, q;
  m u(.a(i), .b(o));
  m v(i, q);
  initial begin
    #1 $display("%b %b", o, q);
    i = 1;
    #1 $display("%b %b", o, q);
  end
endmodule
)",
       "1 1\n0 0\n"},
      {R"(program m(.a(b), .b(a));
  input b;
  output a;
  assign a = ~b;
  initial begin
    #1 $write("%b ", b);
    #2;
  end
endprogram
module t;
  logic i = 0;
  wire o;
  m u(.a(i), .b(o));
  initial #2 $display("%b", o);
endmodule
)",
       "0 1\n"},
  };
  for (const PrintingDesign& each : kDesigns) {
    SCOPED_TRACE(each.design);
    SimFixture f;
    EXPECT_EQ(RunCapture(each.design, f), each.printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(ExplicitPortName, APortNamedLikeItsNetAndTwoPortsOfOneNet) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module m(.a(a), .b(i), .c(i));
  input a;
  inout i;
  initial #1 $write("%b ", a);
endmodule
module t;
  wire p, q;
  assign p = 1'b0;
  m u(.a(1'b1), .b(p), .c(q));
  initial #2 $display("%b %b %b", u.a, p, q);
endmodule
)",
                       f),
            "1 1 0 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NetBehindAnExplicitPort, TakesSeveralDrivers) {
  const PrintingDesign kDesigns[] = {
      {R"(module drv(output o);
  assign o = 0;
endmodule
module mid(.w(x), .v(y));
  inout x;
  output y;
  tri1 k;
  assign x = 1'bz;
  drv d(.o(x));
  assign y = k;
endmodule
module t;
  wire p, q;
  mid m(.w(p), .v(q));
  initial #1 $display("%b %b", p, q);
endmodule
)",
       "0 1\n"},
      {R"(module drv(output [1:0] o);
  assign o = 2'b0z;
endmodule
module mid(.w(x), .v(y));
  inout [1:0] x;
  output y;
  assign x = 2'bz1;
  drv d(.o(x));
  assign y = 1'b1;
  buf b(y, 1'b0);
endmodule
module t;
  wire [1:0] p;
  wire q;
  mid m(.w(p), .v(q));
  initial #1 $display("%b %b", p, q);
endmodule
)",
       "01 x\n"},
      {R"(module drv(output o);
  assign o = 0;
endmodule
module mid(.w({a, b}));
  output a, b;
  assign a = 1'bz;
  drv d(.o(a));
  assign b = 1;
  drv e(.o(b));
endmodule
module t;
  wire [1:0] p;
  mid m(.w(p));
  initial #1 $display("%b", p);
endmodule
)",
       "0x\n"},
      {R"(module drv(output [1:0] o);
  assign o = 2'bz0;
endmodule
module mid(.w(x[0]));
  output [1:0] x;
  assign x = 2'b1z;
  drv d(.o(x));
endmodule
module t;
  wire p;
  mid m(.w(p));
  initial #1 $display("%b", p);
endmodule
)",
       "0\n"},
  };
  for (const PrintingDesign& each : kDesigns) {
    SCOPED_TRACE(each.design);
    SimFixture f;
    EXPECT_EQ(RunCapture(each.design, f), each.printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(ExplicitPortName, TheOutsideNameIsFreeInside) {
  const PrintingDesign kDesigns[] = {
      {R"(module inner(input w, x);
  initial #1 $display("%b %b", w, x);
endmodule
module mid(.w(x));
  input x;
  inner u(.w(w), .x(x));
endmodule
module t;
  mid m(.w(1'b1));
endmodule
)",
       "z 1\n"},
      {R"(module mid(.w(x));
  inout x;
  assign w = 1;
  initial #1 $display("%b %b", w, x);
endmodule
)",
       "1 z\n"},
      {R"(module leaf(input i, output o);
  assign o = ~i;
endmodule
module mid(.w(x));
  input x;
  leaf a(.i(x), .o(w));
  initial #1 $display("%b %b", w, x);
endmodule
module t;
  mid m(.w(1'b0));
endmodule
)",
       "1 0\n"},
      {R"(module leaf(output o);
  assign o = 1;
endmodule
module mid(.w(x), .v(y));
  input x;
  output y;
  leaf w(.o(y));
endmodule
module t;
  wire p;
  mid m(.w(1'b0), .v(p));
  initial #1 $display("%b %b", p, m.x);
endmodule
)",
       "1 0\n"},
      {R"(logic [7:0] w = 8'hA5;
module inner(input [7:0] w, output [7:0] o);
  assign o = w;
endmodule
module mid(.w(x));
  input x;
  wire [7:0] o;
  localparam int B = $bits(w);
  inner u(.w(w), .o);
  initial #1 $display("%h %0d %b %h", w, B, x, o);
endmodule
module t;
  mid m(.w(1'b1));
endmodule
)",
       "a5 8 1 a5\n"},
      {R"(package p;
  logic [3:0] w = 7;
endpackage
module mid(.w(x));
  import p::*;
  input x;
  initial #1 $display("%0d %b", w, x);
endmodule
module t;
  mid m(.w(1'b1));
endmodule
)",
       "7 1\n"},
  };
  for (const PrintingDesign& each : kDesigns) {
    SCOPED_TRACE(each.design);
    SimFixture f;
    EXPECT_EQ(RunCapture(each.design, f), each.printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(ExplicitPortName, AnObjectOfTheOutsideNameIsItsOwn) {
  const PrintingDesign kDesigns[] = {
      {R"(module inner(output w);
  assign w = 1;
endmodule
module mid(.w(x), .v(y));
  output x, y;
  wire w, v;
  assign x = 0;
  assign y = v;
  inner u(.w);
  assign v = w;
endmodule
module t;
  wire p, q;
  mid m(.w(p), .v(q));
  initial #1 $display("%b %b %b", p, q, m.w);
endmodule
)",
       "0 1 1\n"},
      {R"(module mid(.w(x));
  input x;
  logic w;
  initial begin
    w = 0;
    #1 $display("%b %b", x, w);
  end
endmodule
module t;
  mid m(.w(1'b1));
endmodule
)",
       "1 0\n"},
      {R"(module mid(.w(x));
  input x;
  wire [7:0] w;
  localparam int B = $bits(w);
  assign w = 8'hA5;
  initial #1 $display("%h %0d %h %b", w, B, w[7:4], x);
endmodule
module t;
  mid m(.w(1'b1));
endmodule
)",
       "a5 8 a 1\n"},
      {R"(module mid(.w(x));
  input [7:0] x;
  struct packed {logic [7:0] hi; logic signed [3:0] lo;} w;
  initial begin
    w.hi = 8'd5;
    w.lo = 2;
    #1 $display("%0d %h %0d", w.hi, x, w.lo);
  end
endmodule
module t;
  mid m(.w(8'hC9));
endmodule
)",
       "5 c9 2\n"},
      {R"(module mid(.a(b), .b(a));
  input b;
  output [7:0] a;
  logic signed [7:0] a;
  int b;
  initial #1 a = -b;
endmodule
module t;
  int i = 3;
  wire signed [7:0] o;
  mid m(.a(i), .b(o));
  initial #2 $display("%0d %0d", m.b * 4, o);
endmodule
)",
       "12 -3\n"},
      {R"(module inner(inout wand w);
  assign w = 1;
endmodule
module mid(.w(x));
  inout wire x;
  wire w;
  assign x = 0;
  assign w = 0;
  inner u(.w(w));
endmodule
module t;
  wire p;
  assign p = 1;
  mid m(.w(p));
  initial #1 $display("%b %b %b", m.x, m.w, p);
endmodule
)",
       "x 0 x\n"},
  };
  for (const PrintingDesign& each : kDesigns) {
    SCOPED_TRACE(each.design);
    SimFixture f;
    EXPECT_EQ(RunCapture(each.design, f), each.printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(DeclaredAgainBehindAnExplicitPort, IsSignedByEitherDeclaration) {
  ExpectEachPrints({
      {R"(module mid(.w(x), .v(y));
  input signed [3:0] x;
  input [3:0] y;
  wire [3:0] x;
  wire signed [3:0] y;
  initial #1 $display("%0d %0d", x, y);
endmodule
module t;
  mid m(.w(4'hF), .v(4'hE));
endmodule
)",
       "-1 -2\n"},
  });
}

TEST(InterconnectBehindANonAnsiPort, DISABLED_ItPassesADriverOn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module leaf(inout wire w);
  assign w = 1;
endmodule
module mid(.w(x));
  inout interconnect x;
  leaf u(.w(x));
endmodule
module t;
  wire p;
  mid m(.w(p));
  initial #1 $display("%b", p);
endmodule
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(InputPortsOfOneVariable, EachAssignsABitOfItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module m(input .p(v[1]), input .q(v[0]));
  logic [1:0] v;
  initial #1 $write("%b ", v);
endmodule
module n(input .p(w), input .q(w));
  wire w;
  initial #2 $display("%b", w);
endmodule
module t;
  m a(1'b1, 1'b0);
  n b(1'b1, 1'b1);
endmodule
)",
                       f),
            "10 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(InputPortsOfOneVariable, EachUnnamedOneAssignsABitOfItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module a(v[1], v[0]);
  input [1:0] v;
  logic [1:0] v;
  initial #1 $display("%b", v);
endmodule
module t;
  a u(1'b1, 1'b0);
endmodule
)",
                       f),
            "10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(InputListedInPart, MayBeDrivenAsANet) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module a(v[1]);
  input [1:0] v;
  assign v[1] = 1;
  assign v[0] = 1;
  initial #1 $display("%b", v);
endmodule
module t;
  a x(1'bz);
endmodule
)",
                       f),
            "11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
