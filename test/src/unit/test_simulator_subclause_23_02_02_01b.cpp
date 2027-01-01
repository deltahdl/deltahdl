#include <gtest/gtest.h>

#include "fixture_simulator.h"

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

}  // namespace
