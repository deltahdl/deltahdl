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

TEST(MemberTypeReferenceSim, HoldsASumWiderThanTheVariableInIt) {
  EXPECT_EQ(RunSource("module top; logic [6:0] a;"
                      " typedef struct {type(a + 1) m; int k;} t; t v;\n"
                      "  initial begin v.m = 200; v.k = 4;"
                      " $display(\"%0d %0d\", v.m, v.k); end\n"
                      "endmodule\n"),
            "200 4\n");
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

TEST(TypedefMemberReferenceSim, HoldsTheTypeInEachAggregate) {
  EXPECT_EQ(
      RunSource(
          "module top;\n"
          "  typedef logic [6:0] q;\n"
          "  typedef struct { type(q) d; int k; } s_t;\n"
          "  typedef struct packed { type(q) d; bit k; } p_t;\n"
          "  typedef union { type(q) d; bit [2:0] k; } u_t;\n"
          "  s_t s;\n"
          "  p_t p;\n"
          "  u_t u;\n"
          "  initial begin\n"
          "    s.d = 200;\n"
          "    s.k = -3;\n"
          "    p = 8'hFE;\n"
          "    u.d = 200;\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", s.d, s.k,\n"
          "             $bits(s.d), p.d, p.k, $bits(p), u.d, $bits(u.d));\n"
          "  end\n"
          "endmodule\n"),
      "72 -3 7 127 0 8 72 7\n");
}

struct TypedefPlace {
  std::string_view opening;
  std::string_view closing;
};

constexpr TypedefPlace kTypedefPlaces[] = {
    {"typedef logic [6:0] q;\nmodule top;\n"
     "  typedef struct { type(q) d; int k; } t;\n",
     "endmodule\n"},
    {"package p;\n  typedef logic [6:0] q;\nendpackage\nmodule top;\n"
     "  typedef struct { type(p::q) d; int k; } t;\n",
     "endmodule\n"},
    {"package p;\n  typedef logic [6:0] q;\nendpackage\nimport p::*;\n"
     "module top;\n  typedef struct { type(q) d; int k; } t;\n",
     "endmodule\n"},
    {"class C;\n  typedef logic [6:0] q;\nendclass\nmodule top;\n"
     "  typedef struct { type(C::q) d; int k; } t;\n",
     "endmodule\n"},
    {"module top;\n  typedef logic [6:0] q;\n"
     "  typedef struct { type(q) d; int k; } t;\n",
     "endmodule\n"},
    {"module top;\n  if (1) begin : g\n  typedef logic [6:0] q;\n"
     "  typedef struct { type(q) d; int k; } t;\n",
     "  end\nendmodule\n"},
};

TEST(TypedefMemberReferenceSim, HoldsTheTypeInEachPlace) {
  for (const TypedefPlace& place : kTypedefPlaces) {
    const std::string kSource =
        std::string(place.opening)
            .append(
                "  t s;\n  initial begin\n    s.d = 200;\n    s.k = -3;\n"
                "    $display(\"%0d %0d %0d\", s.d, s.k, $bits(s.d));\n"
                "  end\n")
            .append(place.closing);
    SCOPED_TRACE(kSource);
    EXPECT_EQ(RunSource(kSource), "72 -3 7\n");
  }
}

TEST(TypedefMemberReferenceSim, HoldsATypedefOfEachType) {
  EXPECT_EQ(
      RunSource(
          "class C;\n"
          "  int n;\n"
          "endclass\n"
          "module top;\n"
          "  typedef string text_t;\n"
          "  typedef real real_t;\n"
          "  typedef enum { A, B = 5 } enum_t;\n"
          "  typedef struct { shortint a; byte b; } pair_t;\n"
          "  typedef C class_t;\n"
          "  typedef struct {\n"
          "    type(text_t) s;\n"
          "    type(real_t) r;\n"
          "    type(enum_t) e;\n"
          "    type(pair_t) p;\n"
          "    type(class_t) c;\n"
          "    int k;\n"
          "  } t;\n"
          "  t v;\n"
          "  initial begin\n"
          "    v.s = \"ab\";\n"
          "    v.r = 2.5;\n"
          "    v.e = B;\n"
          "    v.p.a = 300;\n"
          "    v.p.b = -7;\n"
          "    v.c = new;\n"
          "    v.c.n = 9;\n"
          "    v.k = 4;\n"
          "    $display(\"%s %0.2f %0d %0d %0d %0d %0d\", v.s, v.r, v.e,\n"
          "             v.p.a, v.p.b, v.c.n, v.k);\n"
          "  end\n"
          "endmodule\n"),
      "ab 2.50 5 300 -7 9 4\n");
}

TEST(TypedefMemberReferenceSim, HoldsEachInstancesTypeParameter) {
  EXPECT_EQ(
      RunSource(
          "module sub #(type T = byte);\n"
          "  typedef struct { type(T) d; int k; } t;\n"
          "  t s;\n"
          "  int w;\n"
          "  initial begin\n"
          "    s.d = 300;\n"
          "    w = $bits(s.d);\n"
          "  end\n"
          "endmodule\n"
          "module top;\n"
          "  sub a();\n"
          "  sub #(.T(shortint)) b();\n"
          "  initial #1 $display(\"%0d %0d %0d %0d\", a.s.d, a.w, b.s.d,\n"
          "                      b.w);\n"
          "endmodule\n"),
      "44 8 300 16\n");
}

TEST(TypedefMemberReferenceSim, HoldsTheTypeInEachElementOfAnArray) {
  EXPECT_EQ(
      RunSource("module top;\n"
                "  typedef shortint q;\n"
                "  typedef struct { type(q) d [2]; int k; } t;\n"
                "  t s;\n"
                "  initial begin\n"
                "    s.d[0] = 9;\n"
                "    s.d[1] = 70000;\n"
                "    s.k = 4;\n"
                "    $display(\"%0d %0d %0d %0d %0d\", s.d[0], s.d[1], s.k,\n"
                "             $size(s.d), $bits(s.d[0]));\n"
                "  end\n"
                "endmodule\n"),
      "9 4464 4 2 16\n");
}

TEST(TypedefMemberReferenceSim, DISABLED_AnElementOfAnArrayKeepsItsSign) {
  EXPECT_EQ(RunSource("module top;\n"
                      "  typedef shortint q;\n"
                      "  typedef struct { type(q) d [2]; int k; } t;\n"
                      "  t s;\n"
                      "  initial begin\n"
                      "    s.d[1] = -8;\n"
                      "    $display(\"%0d %0d\", s.d[1], s.d[1] < 0);\n"
                      "  end\n"
                      "endmodule\n"),
            "-8 1\n");
}

TEST(TypedefMemberReferenceSim, DISABLED_AnEnumerationMemberHasItsMethods) {
  EXPECT_EQ(RunSource("module top;\n"
                      "  typedef enum { A, B } q;\n"
                      "  typedef struct { type(q) d; int k; } t;\n"
                      "  t s;\n"
                      "  initial begin\n"
                      "    s.d = B;\n"
                      "    $display(\"%s %0d\", s.d.name(), s.d.num());\n"
                      "  end\n"
                      "endmodule\n"),
            "B 2\n");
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
