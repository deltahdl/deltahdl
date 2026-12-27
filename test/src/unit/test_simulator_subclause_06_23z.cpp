#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kWidthClass =
    "class X #(type T = int);\n"
    "  static function int w(); T v; return $bits(v); endfunction\n"
    "endclass\n"
    "module top;\n"
    "logic c = 0;\n"
    "logic [4:0] m;\n"
    "logic [1:0] k2;\n"
    "real r;\n"
    "int held = 0;\n"
    "initial begin\n"
    "  #1 c = 1;\n"
    "  #1 $display(\"%b\", held);\n"
    "end\n";

std::string Printed(std::string_view items) {
  SimFixture f;
  return RunCapture(
      std::string(kWidthClass).append(items).append("endmodule\n"), f);
}

std::string Held(std::string_view bits) {
  return std::string(32 - bits.size(), '0').append(bits).append("\n");
}

TEST(ScopePrefixUntypedFormalTypeRefSim, TakesEachInstancesActualType) {
  EXPECT_EQ(
      Printed("property p(x); @(posedge c) X#(type(x))::w() == 5; endproperty\n"
              "property t(x); @(posedge c) 1 ##0 X#(type(x))::w() == 5;\n"
              "endproperty\n"
              "sequence q(x); X#(type(x))::w() == 5; endsequence\n"
              "property e(x); @(posedge c) X#(type(x + 9'd0))::w() == 9;\n"
              "endproperty\n"
              "property two(x, int b); @(posedge c) X#(type(x))::w() == b;\n"
              "endproperty\n"
              "property d(int b, untyped x = m); X#(type(x))::w() == b;\n"
              "endproperty\n"
              "assert property (p(m)) held[0] = 1;\n"
              "assert property (t(m)) held[1] = 1;\n"
              "assert property (@(posedge c) q(m)) held[2] = 1;\n"
              "assert property (e(m)) held[3] = 1;\n"
              "assert property (two(m, 5)) held[4] = 1;\n"
              "assert property (two(k2, 2)) held[5] = 1;\n"
              "assert property (@(posedge c) d(5)) held[6] = 1;\n"
              "assert property (two(r, 64)) held[7] = 1;\n"),
      Held("11111111"));
}

TEST(ScopePrefixUntypedFormalTypeRefSim, TakesALetsActualType) {
  EXPECT_EQ(Printed("let l(x) = X#(type(x))::w();\n"
                    "initial begin\n"
                    "  let b(x) = X#(type(x))::w();\n"
                    "  $display(\"%0d %0d %0d\", l(m), l(k2), b(m));\n"
                    "end\n"),
            "5 2 5\n" + Held(""));
}

TEST(ScopePrefixUntypedFormalTypeRefSim, FormalHidesTheScopesName) {
  EXPECT_EQ(
      Printed("logic [8:0] x;\n"
              "property h(x); @(posedge c) X#(type(x))::w() == 5; endproperty\n"
              "let l(x) = X#(type(x))::w();\n"
              "assert property (h(m)) held[0] = 1;\n"
              "initial $display(\"%0d\", l(m));\n"),
      "5\n" + Held("1"));
}

std::string RunSource(const std::string& source) {
  SimFixture f;
  return RunCapture(source, f);
}

constexpr std::string_view kMemberPlaces[] = {
    ("module m;\n  logic [6:0] y;\n  initial begin\n"
     "    struct { type(y) f; int k; } s;\n"),
    ("module m;\n  initial begin\n    logic [6:0] y;\n"
     "    struct { type(y) f; int k; } s;\n"),
    ("module m;\n  logic [6:0] y;\n  initial begin\n"
     "    typedef struct { type(y) f; int k; } t;\n    t s;\n"),
    ("module m;\n  logic [6:0] y;\n  typedef struct { type(y) f; int k; } t;\n"
     "  t s;\n  initial begin\n"),
    ("logic [6:0] y;\nstruct { type(y) f; int k; } s;\n"
     "module m;\n  initial begin\n"),
    ("package p;\n  logic [6:0] y;\n  struct { type(y) f; int k; } s;\n"
     "endpackage\nmodule m;\n  import p::*;\n  initial begin\n"),
    ("package p;\n  logic [6:0] y;\n  typedef struct { type(y) f; int k; } t;\n"
     "endpackage\nmodule m;\n  p::t s;\n  initial begin\n"),
    ("package p;\n  logic [6:0] y;\n  struct { type(y + 7'd1) f; int k; } s;\n"
     "endpackage\nmodule m;\n  import p::*;\n  initial begin\n"),
    ("package p;\n  logic [6:0] y;\n  var type(y) x;\n"
     "  struct { type(x) f; int k; } s;\n"
     "endpackage\nmodule m;\n  import p::*;\n  initial begin\n"),
    ("package p;\n  logic [6:0] y;\n  var type(y + 7'd1) x;\n"
     "  struct { type(x) f; int k; } s;\n"
     "endpackage\nmodule m;\n  import p::*;\n  initial begin\n"),
    ("package p;\n  logic [6:0] y;\n  parameter type(y) x = 1;\n"
     "  struct { type(x) f; int k; } s;\n"
     "endpackage\nmodule m;\n  import p::*;\n  initial begin\n"),
};

TEST(MemberTypeReferenceSim, HoldsTheReferencedTypeInEachPlace) {
  for (std::string_view place : kMemberPlaces) {
    const std::string kSource = std::string(place).append(
        "    s.f = 200;\n    s.k = -3;\n"
        "    $display(\"%0d %0d %0d\", s.f, s.k, $bits(s));\n"
        "  end\nendmodule\n");
    SCOPED_TRACE(kSource);
    EXPECT_EQ(RunSource(kSource), "72 -3 39\n");
  }
}

TEST(MemberTypeReferenceSim, HoldsTheReferencedTypeInANestedStructure) {
  EXPECT_EQ(RunSource("module m;\n"
                      "  logic [6:0] y;\n"
                      "  struct { struct { type(y) f; } v; int k; } s;\n"
                      "  initial begin\n"
                      "    s.v.f = 200;\n"
                      "    $display(\"%0d %0d\", s.v.f, $bits(s));\n"
                      "  end\n"
                      "endmodule\n"),
            "72 39\n");
}

TEST(MemberTypeReferenceSim, HoldsTheReferencedTypeInAClassProperty) {
  EXPECT_EQ(RunSource("module m;\n"
                      "  logic [6:0] y;\n"
                      "  class C;\n"
                      "    struct { type(y) f; int k; } s;\n"
                      "  endclass\n"
                      "  C c = new;\n"
                      "  initial begin\n"
                      "    c.s.f = 200;\n"
                      "    c.s.k = -3;\n"
                      "    $display(\"%0d %0d\", c.s.f, c.s.k);\n"
                      "  end\n"
                      "endmodule\n"),
            "72 -3\n");
}

TEST(MemberTypeReferenceSim, HoldsTheReferencedTypeInAFormalAndAReturnType) {
  EXPECT_EQ(
      RunSource(
          "module m;\n"
          "  logic [6:0] y;\n"
          "  function automatic void show(\n"
          "      input struct packed { type(y) f; bit k; } a);\n"
          "    $display(\"%0d %0d %0d\", $bits(a), a.f, a.k);\n"
          "  endfunction\n"
          "  function automatic struct packed { type(y) f; bit k; } g();\n"
          "    return 9'h1FF;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    show(8'hFE);\n"
          "    $display(\"%0d\", g());\n"
          "  end\n"
          "endmodule\n"),
      "8 127 0\n255\n");
}

TEST(MemberTypeReferenceSim, HoldsTheReferencedTypeInAPackagesNettype) {
  EXPECT_EQ(
      RunSource(
          "package p;\n"
          "  logic [6:0] y;\n"
          "  nettype struct packed { type(y) f; logic k; } nt;\n"
          "  nettype struct packed { type(y + 7'd1) f; logic k; } xt;\n"
          "  nettype type(y + 9'd1) wt;\n"
          "endpackage\n"
          "module m;\n"
          "  p::nt n;\n"
          "  p::xt x;\n"
          "  p::wt w;\n"
          "  initial $display(\"%0d %0d %0d\", $bits(n), $bits(x), $bits(w));\n"
          "endmodule\n"),
      "8 8 9\n");
}

TEST(MemberTypeReferenceSim, KeepsTheDimensionsOfTheArrayItNames) {
  EXPECT_EQ(
      RunSource("module m;\n"
                "  logic [6:0] y;\n"
                "  int ar[3];\n"
                "  struct { type(ar) g; type(y) f; } s;\n"
                "  struct { type(ar) h[2]; } d;\n"
                "  initial begin\n"
                "    s.g[0] = 4;\n"
                "    s.g[2] = 9;\n"
                "    $display(\"%0d %0d %0d %0d\", s.g[0], s.g[2], $bits(s),\n"
                "             $bits(d));\n"
                "  end\n"
                "endmodule\n"),
      "4 9 103 192\n");
}

TEST(PackageTypeReferenceSim, AParametersValueCountsReferencedWidths) {
  EXPECT_EQ(RunSource("package p;\n"
                      "  logic [6:0] y;\n"
                      "  parameter type(y) w = 1;\n"
                      "  parameter x = {w, w};\n"
                      "  typedef type(x) t;\n"
                      "endpackage\n"
                      "module m;\n"
                      "  p::t v;\n"
                      "  initial $display(\"%0d\", $bits(v));\n"
                      "endmodule\n"),
            "14\n");
}

constexpr std::string_view kArrays =
    "package p;\n"
    "  int arr[3];\n"
    "  int dyn[];\n"
    "endpackage\n";

TEST(ArrayTypeReferenceSim, APortTakesTheDimensionsOfTheArrayItNames) {
  EXPECT_EQ(
      RunSource(
          std::string(kArrays) +
          "module child(input var type(p::arr) i, k, input var type(i) j);\n"
          "  initial #1 $display(\"%0d %0d %0d %0d %0d\", i[0], i[2], k[1], "
          "j[1],\n"
          "                      $bits(j));\n"
          "endmodule\n"
          "module top;\n"
          "  int one[3] = '{5, 6, 7};\n"
          "  int two[3] = '{8, 9, 10};\n"
          "  child s(one, one, two);\n"
          "endmodule\n"),
      "5 7 6 9 96\n");
}

TEST(ArrayTypeReferenceSim, APortTakesADynamicDimension) {
  EXPECT_EQ(RunSource(std::string(kArrays) +
                      "module child(input var type(p::dyn) q);\n"
                      "  initial #1 $display(\"%0d\", q.size());\n"
                      "endmodule\n"
                      "module top;\n"
                      "  int x[];\n"
                      "  child s(x);\n"
                      "endmodule\n"),
            "0\n");
}

TEST(ArrayTypeReferenceSim, AHeaderParameterTakesTheDimensionsInEachInstance) {
  EXPECT_EQ(
      RunSource(std::string(kArrays) +
                "module c #(parameter int D = 1,\n"
                "           parameter type(p::arr) A = '{1, 2, 3},\n"
                "           parameter type(A) B = '{4, 5, 6});\n"
                "  initial #D $display(\"%0d %0d %0d\", A[0], A[2], B[1]);\n"
                "endmodule\n"
                "module top;\n"
                "  c u();\n"
                "  c #(.D(2), .A('{7, 8, 9})) v();\n"
                "endmodule\n"),
      "1 3 5\n7 9 5\n");
}

TEST(TypeOperatorOperandSim, DISABLED_ALetInstanceHasTheTypeOfItsBody) {
  EXPECT_EQ(RunSource("module top;\n"
                      "  logic [6:0] r;\n"
                      "  let l(x) = {x, x};\n"
                      "  typedef type(l(r)) t;\n"
                      "  t v;\n"
                      "  initial begin\n"
                      "    v = '1;\n"
                      "    $display(\"%0d %0d\", v, $bits(t));\n"
                      "  end\n"
                      "endmodule\n"),
            "16383 14\n");
}

TEST(TypeOperatorOperandSim, DISABLED_ATypedefOfThisNamesTheClassAroundIt) {
  EXPECT_EQ(RunSource("module top;\n"
                      "  class C;\n"
                      "    logic [6:0] x;\n"
                      "    typedef type(this) y;\n"
                      "  endclass\n"
                      "  typedef C::y t;\n"
                      "  t v;\n"
                      "  initial begin\n"
                      "    v = new;\n"
                      "    v.x = '1;\n"
                      "    $display(\"%0d\", v.x);\n"
                      "  end\n"
                      "endmodule\n"),
            "127\n");
}

TEST(TypeOperatorOperandSim, DISABLED_EachTriggeredInAConcatenationIsABit) {
  EXPECT_EQ(RunSource("module top;\n"
                      "  event e;\n"
                      "  typedef type({e.triggered, e.triggered,"
                      " e.triggered}) t;\n"
                      "  t v;\n"
                      "  initial begin\n"
                      "    v = '1;\n"
                      "    $display(\"%0d %0d\", v, $bits(t));\n"
                      "  end\n"
                      "endmodule\n"),
            "7 3\n");
}

}  // namespace
