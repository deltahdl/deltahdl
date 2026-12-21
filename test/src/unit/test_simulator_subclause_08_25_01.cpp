#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(ParameterizedScopeResolutionSim, BothClassAndLocalParamsReadable) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C #(parameter int p = 10);\n"
      "  parameter int q = 20;\n"
      "endclass\n"
      "module t;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = C#()::p;\n"
      "    b = C#()::q;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 10u}, {"b", 20u}});
}

TEST(ParameterizedScopeResolutionSim, TwoSpecializationsReturnDifferentValues) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "virtual class C #(parameter int W = 8);\n"
      "  static function int get_w;\n"
      "    get_w = W;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = C#(3)::get_w();\n"
      "    b = C#(7)::get_w();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 3u}, {"b", 7u}});
}

TEST(ParameterizedScopeResolutionSim,
     SpecificSpecializationValueAccessUsesOverride) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C #(parameter int p = 1);\n"
      "endclass\n"
      "module t;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = C#(3)::p;\n"
      "    b = C#(7)::p;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 3u}, {"b", 7u}});
}

TEST(ParameterizedScopeResolutionSim,
     OutOfBlockMethodTakesValueFromCallSiteSpecialization) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C #(parameter int p = 1);\n"
      "  extern static function int f();\n"
      "endclass\n"
      "function int C::f();\n"
      "  return p;\n"
      "endfunction\n"
      "module t;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = C#()::f();\n"
      "    b = C#(5)::f();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 1u}, {"b", 5u}});
}

TEST(ParameterizedScopeResolutionSim,
     ScopeResolvedParamInMethodTracksActiveSpecialization) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "virtual class C #(parameter int p = 1);\n"
      "  static function int f();\n"
      "    return p + C::p;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = C#()::f();\n"
      "    b = C#(5)::f();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 2u}, {"b", 10u}});
}

TEST(ParameterizedScopeResolutionSim, SpecializationArgumentFromLocalparam) {
  EXPECT_EQ(RunAndGet("class C #(parameter int p = 1);\n"
                      "endclass\n"
                      "module t;\n"
                      "  localparam int K = 6;\n"
                      "  int result;\n"
                      "  initial result = C#(K)::p;\n"
                      "endmodule\n",
                      "result"),
            6u);
}

TEST(ParameterizedScopeResolutionSim,
     SpecializationArgumentFromModuleParameter) {
  EXPECT_EQ(RunAndGet("class C #(parameter int p = 1);\n"
                      "endclass\n"
                      "module t #(parameter int W = 9);\n"
                      "  int result;\n"
                      "  initial result = C#(W)::p;\n"
                      "endmodule\n",
                      "result"),
            9u);
}

TEST(ParameterizedScopeResolutionSim,
     SpecializationLeavesLocalParameterUnchanged) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C #(parameter int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module t;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = C#(3)::p;\n"
      "    b = C#(3)::q;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 3u}, {"b", 5u}});
}

TEST(ParameterizedScopeResolutionSim, NamedSpecializationOverrideResolves) {
  EXPECT_EQ(RunAndGet("class C #(parameter int p = 1);\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial result = C#(.p(3))::p;\n"
                      "endmodule\n",
                      "result"),
            3u);
}

TEST(ParameterizedScopeResolutionSim,
     DefaultScopeAccessFoldsAsConstantExpression) {
  EXPECT_EQ(RunAndGet("class C #(parameter int p = 3);\n"
                      "endclass\n"
                      "module t;\n"
                      "  localparam int W = C#()::p;\n"
                      "  int result;\n"
                      "  initial result = W;\n"
                      "endmodule\n",
                      "result"),
            3u);
}

TEST(ParameterizedScopeResolutionSim,
     SpecificSpecializationFoldsInConstantExpression) {
  EXPECT_EQ(RunAndGet("class C #(parameter int p = 1);\n"
                      "endclass\n"
                      "module t;\n"
                      "  localparam int W = C#(4)::p;\n"
                      "  int result;\n"
                      "  initial result = W;\n"
                      "endmodule\n",
                      "result"),
            4u);
}

TEST(ParameterizedScopeResolutionSim,
     UnadornedScopeInsideClassSelectsParameterOverLocal) {
  EXPECT_EQ(RunAndGet("class C #(parameter int p = 1);\n"
                      "  static function int g();\n"
                      "    int p = 99;\n"
                      "    return C::p;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial result = C#()::g();\n"
                      "endmodule\n",
                      "result"),
            1u);
}

TEST(ParameterizedScopeResolutionSim,
     ScopeResolutionThroughATypedefOfTheDefaultSpecialization) {
  EXPECT_EQ(RunAndGet("class C #(int p = 1);\n"
                      "  parameter int q = 5;\n"
                      "endclass\n"
                      "module t;\n"
                      "  typedef C T;\n"
                      "  int result;\n"
                      "  initial result = T::p * 100 + T::q * 10 + C#()::p;\n"
                      "endmodule\n",
                      "result"),
            151u);
}

TEST(ParameterizedScopeResolutionSim,
     StaticPropertyThroughATypedefOfAPlainClass) {
  EXPECT_EQ(RunAndGet("class K;\n"
                      "  static int n = 6;\n"
                      "endclass\n"
                      "module t;\n"
                      "  typedef K KT;\n"
                      "  int result;\n"
                      "  initial result = KT::n + 30;\n"
                      "endmodule\n",
                      "result"),
            36u);
}

TEST(ParameterizedScopeResolutionSim,
     BitsOfATypeParameterInAStaticMethodOfASpecialization) {
  EXPECT_EQ(RunAndGet("package p;\n"
                      "  class Box #(type T = int);\n"
                      "    static function int bits(); return $bits(T);\n"
                      "    endfunction\n"
                      "  endclass\n"
                      "endpackage\n"
                      "module t;\n"
                      "  import p::*;\n"
                      "  int out;\n"
                      "  initial out = Box#(byte)::bits() * 10000 +\n"
                      "                p::Box#(byte)::bits() * 100 +\n"
                      "                p::Box#(shortint)::bits();\n"
                      "endmodule\n",
                      "out"),
            8u * 10000u + 8u * 100u + 16u);
}

TEST(ParameterizedScopeResolutionSim,
     BitsOfATypeParameterInAStaticMethodOfTheDefaultSpecialization) {
  EXPECT_EQ(RunAndGet("class Box #(type T = byte);\n"
                      "  static function int bits(); return $bits(T);\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int out;\n"
                      "  initial out = Box#()::bits() * 100 +\n"
                      "                Box#(shortint)::bits();\n"
                      "endmodule\n",
                      "out"),
            8u * 100u + 16u);
}

TEST(ParameterizedScopeResolutionSim,
     BitsOfARangedTypedefOrNamedTypeActualInAStaticMethod) {
  EXPECT_EQ(RunAndGet("class Box #(type T = int);\n"
                      "  static function int bits(); return $bits(T);\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  typedef bit [19:0] word_t;\n"
                      "  int out;\n"
                      "  initial out = Box#(logic [11:0])::bits() * 10000 +\n"
                      "                Box#(int unsigned)::bits() * 100 +\n"
                      "                Box#(.T(word_t))::bits();\n"
                      "endmodule\n",
                      "out"),
            12u * 10000u + 32u * 100u + 20u);
}

TEST(ParameterizedScopeResolutionSim,
     BitsOfATypeParameterInAStaticTaskOfASpecialization) {
  EXPECT_EQ(RunAndGet("class Box #(type T = int);\n"
                      "  static task show(output int o);\n"
                      "    #1 o = $bits(T);\n"
                      "  endtask\n"
                      "endclass\n"
                      "module t;\n"
                      "  int a, b, out;\n"
                      "  initial begin\n"
                      "    Box#(shortint)::show(a);\n"
                      "    Box#()::show(b);\n"
                      "    out = a * 100 + b;\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            16u * 100u + 32u);
}

TEST(ParameterizedScopeResolutionSim,
     BitsOfATypeParameterInAStaticTaskOfAPackageClassSpecialization) {
  EXPECT_EQ(RunAndGet("package p;\n"
                      "  class Box #(type T = int);\n"
                      "    static task show(output int o);\n"
                      "      #1 o = $bits(T);\n"
                      "    endtask\n"
                      "  endclass\n"
                      "endpackage\n"
                      "module t;\n"
                      "  int a, b, c, out;\n"
                      "  initial begin\n"
                      "    p::Box#(byte)::show(a);\n"
                      "    p::Box#(shortint)::show(b);\n"
                      "    p::Box#()::show(c);\n"
                      "    out = a * 10000 + b * 100 + c;\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            8u * 10000u + 16u * 100u + 32u);
}

TEST(ParameterizedScopeResolutionSim,
     BareStaticCallInsideAStaticMethodOfASpecialization) {
  EXPECT_EQ(RunAndGet("class C #(int N = 1);\n"
                      "  static function int helper();\n"
                      "    return N * 2;\n"
                      "  endfunction\n"
                      "  static function int outer();\n"
                      "    return helper() + N;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    result = C#(5)::outer();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            15u);
}

TEST(ParameterizedScopeResolutionSim,
     BareInheritedStaticCallInsideAStaticMethodOfASpecialization) {
  EXPECT_EQ(RunAndGet("class Q;\n"
                      "  int n = 3;\n"
                      "  function int size(); return n; endfunction\n"
                      "endclass\n"
                      "class C #(type T = int);\n"
                      "  static function void m_get_q(ref Q q, input T obj);\n"
                      "    q = new;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class D #(type T = int) extends C#(T);\n"
                      "  static function int get_first(input T obj);\n"
                      "    Q q;\n"
                      "    m_get_q(q, obj);\n"
                      "    return q == null ? 7 : q.size();\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class Iter #(type T = int);\n"
                      "  function int first();\n"
                      "    return D#(T)::get_first(0);\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    static Iter#(int) it = new;\n"
                      "    result = it.first();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            3u);
}

TEST(ParameterizedScopeResolutionSim, StaticPropertyReadsItsSpecialization) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class vector #(int size = 1);\n"
      "  static int count = 0;\n"
      "  function new(); count++; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  vector #(1) x1 = new, y1 = new;\n"
      "  vector #(4) x4 = new;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = vector#(1)::count;\n"
      "    b = vector#(4)::count;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 2u}, {"b", 1u}});
}

TEST(ParameterizedScopeResolutionSim,
     StaticInitializerRunsForTheScopeNamedSpecialization) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class V #(int size = 1);\n"
      "  static const int W = size;\n"
      "endclass\n"
      "module t;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = V#(4)::W;\n"
      "    b = V#(8)::W;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 4u}, {"b", 8u}});
}

TEST(ParameterizedScopeResolutionSim,
     StaticMethodCallRunsAgainstItsSpecialization) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class counter #(int size = 1);\n"
      "  static int count = 0;\n"
      "  function new(); count++; endfunction\n"
      "  static function int get(); return count; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  counter #(1) x1 = new, y1 = new;\n"
      "  counter #(4) x4 = new;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = counter#(1)::get();\n"
      "    b = counter#(4)::get();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 2u}, {"b", 1u}});
}

TEST(ParameterizedScopeResolutionSim,
     UnadornedScopeInsideClassReadsItsSpecializationStaticProperty) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class counter #(int size = 1);\n"
      "  static int count = 0;\n"
      "  function new(); count++; endfunction\n"
      "  static function int get(); return counter::count; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  counter #(1) x1 = new, y1 = new;\n"
      "  counter #(4) x4 = new;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = counter#(1)::get();\n"
      "    b = counter#(4)::get();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 2u}, {"b", 1u}});
}

TEST(ParameterizedScopeResolutionSim,
     TypeActualsOfAScopeNameTheSpecializationTheirTypesGive) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C #(type T = int);\n"
      "  static int n;\n"
      "  static function void set(int v); n = v; endfunction\n"
      "  function int get(); return n; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C #(byte) cb = new;\n"
      "  int a, b, c;\n"
      "  initial begin\n"
      "    C#(byte)::set(1);\n"
      "    C#(shortint)::set(2);\n"
      "    a = C#(byte)::n;\n"
      "    b = C#(shortint)::n;\n"
      "    c = cb.get();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 1u}, {"b", 2u}, {"c", 1u}});
}

TEST(ParameterizedScopeResolutionSim,
     TypeParameterOfTheRunningClassInAScopeListIsItsActual) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Box #(type T = int);\n"
      "  static function int w(); return $bits(T); endfunction\n"
      "endclass\n"
      "class Reg #(type T = int);\n"
      "  static function int sw(); return Box#(T)::w(); endfunction\n"
      "  function int iw(); return Box#(T)::w(); endfunction\n"
      "endclass\n"
      "module t;\n"
      "  Reg #(shortint) r = new;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = Reg#(byte)::sw();\n"
      "    b = r.iw();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 8u}, {"b", 16u}});
}

TEST(ParameterizedScopeResolutionSim,
     DefaultSpecializationsTypedefNamesTheSpecializationOfItsDefault) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class R #(type T = int);\n"
      "  static int id;\n"
      "endclass\n"
      "class Own #(type T = int);\n"
      "  typedef R #(T) rsrc_t;\n"
      "  function int td(); return rsrc_t::id; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  Own #(int) o = new;\n"
      "  Own #(byte) b = new;\n"
      "  int a, c;\n"
      "  initial begin\n"
      "    R#(int)::id = 7;\n"
      "    R#(byte)::id = 9;\n"
      "    a = o.td();\n"
      "    c = b.td();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 7u}, {"c", 9u}});
}

TEST(ParameterizedScopeResolutionSim,
     StaticTaskOfASpecializationReadsItsOwnStaticProperty) {
  EXPECT_EQ(RunAndGet("class C #(int N = 1);\n"
                      "  static int s = N;\n"
                      "  static task t(output int r); r = s; endtask\n"
                      "endclass\n"
                      "module t;\n"
                      "  int a, b, out;\n"
                      "  initial begin\n"
                      "    C#(4)::t(a);\n"
                      "    C#(7)::t(b);\n"
                      "    out = a * 100 + b;\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            4u * 100u + 7u);
}

TEST(ParameterizedScopeResolutionSim,
     DefaultSpecializationStaticInitializerReadsTheDefault) {
  EXPECT_EQ(RunAndGet("class P #(int N = 3);\n"
                      "  static int s = N;\n"
                      "  static int k = N * 10;\n"
                      "  function int ird(); return s; endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  P p;\n"
                      "  P #(3) q;\n"
                      "  int out;\n"
                      "  initial begin\n"
                      "    p = new; q = new;\n"
                      "    out = P#()::s * 1000 + p.ird() * 100 + q.s * 10 +\n"
                      "          P#()::k / 10;\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            3333u);
}

TEST(ParameterizedScopeResolutionSim, LocalParameterReadThroughAHandle) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module top;\n"
      "  typedef C T;\n"
      "  T obj = new();\n"
      "  int u = obj.q;\n"
      "  int r1;\n"
      "  initial r1 = u;\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 5u}});
}

TEST(ParameterizedScopeResolutionSim,
     SpecializationParameterIsReadWhereNoConstantIsAsked) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Z #(int P); parameter int K = 2; localparam int N = P * 2; "
      "endclass\n"
      "class ZD #(int P = 1); parameter int K = 2; localparam int N = P * 2; "
      "endclass\n"
      "module child #(parameter int Q = 0);\n"
      "endmodule\n"
      "module top;\n"
      "  localparam int B1 = Z#(3)::K;\n"
      "  localparam int B2 = ZD#(3)::N;\n"
      "  logic [Z#(3)::P:0] v;\n"
      "  if (Z#(3)::P == 3) begin : g\n"
      "    localparam int G = 1;\n"
      "  end\n"
      "  child #(.Q(Z#(3)::N)) c();\n"
      "  int x = 3;\n"
      "  int r1, r2, r3, r4, r5, r6;\n"
      "  initial begin\n"
      "    r1 = B1; r2 = B2; r3 = $bits(v); r4 = g.G; r5 = c.Q;\n"
      "    case (x) Z#(3)::P: r6 = 1; default: r6 = 9; endcase\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(
      f, design,
      {{"r1", 2u}, {"r2", 6u}, {"r3", 4u}, {"r4", 1u}, {"r5", 6u}, {"r6", 1u}});
}

TEST(ParameterizedScopeResolutionSim,
     NestedAndModuleClassSpecializationsGiveConstantsTheirValues) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C #(parameter P = 3); endclass\n"
      "class MC #(int P = 1); localparam int N = 3 * P; endclass\n"
      "class O;\n"
      "  localparam int X = 9;\n"
      "  class D #(parameter P = 7); localparam L = P * 100; endclass\n"
      "  class C #(parameter P = 3); localparam L = P + 1; endclass\n"
      "endclass\n"
      "module child #(parameter int Q = 0, parameter int S = O::C#(2)::P);\n"
      "endmodule\n"
      "module top #(parameter int HP = C#(2)::P, parameter int HN = "
      "O::C#(2)::P,\n"
      "             parameter int HM = MC#(3)::N);\n"
      "  class MC #(int P = 1); localparam int N = 2 * P; endclass\n"
      "  logic [O::C#(2)::P:0] v;\n"
      "  int u [O::C#(2)::P];\n"
      "  localparam int Q1 = O::C#(2)::P;\n"
      "  localparam int Q2 = O::C#(2)::L;\n"
      "  localparam int Q3 = O::C#()::P;\n"
      "  if (O::C#(2)::P == 2) begin : g\n"
      "    localparam int G = 1;\n"
      "  end else begin : g\n"
      "    localparam int G = 0;\n"
      "  end\n"
      "  child #(.Q(O::C#(2)::P)) c();\n"
      "  int a [MC#(3)::N];\n"
      "  localparam int L = MC#(3)::N;\n"
      "  logic [MC#(3)::N-1:0] w;\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14;\n"
      "  int r15, r16;\n"
      "  initial begin\n"
      "    r1 = $bits(v); r2 = $size(u); r3 = Q1; r4 = Q2; r5 = Q3;\n"
      "    r6 = g.G; r7 = c.Q; r8 = c.S; r9 = $size(a); r10 = L;\n"
      "    r11 = $bits(w); r12 = HP; r13 = HN; r14 = HM;\n"
      "    r15 = O::C#(2)::P; r16 = MC#(3)::N;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  LowerRunAndCheck(f, design,
                   {{"r1", 3u},
                    {"r2", 2u},
                    {"r3", 2u},
                    {"r4", 3u},
                    {"r5", 3u},
                    {"r6", 1u},
                    {"r7", 2u},
                    {"r8", 2u},
                    {"r9", 6u},
                    {"r10", 6u},
                    {"r11", 6u},
                    {"r12", 2u},
                    {"r13", 2u},
                    {"r14", 9u},
                    {"r15", 2u},
                    {"r16", 6u}});
}

TEST(ParameterizedScopeResolutionSim,
     AParameterThroughASpecializationTakesItsDeclaredType) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "typedef bit [7:0] T;\n"
      "class O #(type T = logic [3:0], int W = 4, type U = logic [W-1:0],\n"
      "          type V = T);\n"
      "  localparam T OT = 100;\n"
      "  localparam T [1:0] OD = 1000;\n"
      "  localparam U OU = 100;\n"
      "  localparam V OV = 100;\n"
      "  typedef T [1:0] pair_t;\n"
      "  localparam pair_t OP = 1000;\n"
      "endclass\n"
      "class P #(type X = T, type T = logic [3:0]);\n"
      "  localparam X PX = 300;\n"
      "endclass\n"
      "class E #(type T = logic [3:0], T V = 100);\n"
      "endclass\n"
      "class D #(logic [3:0] DL = 4'd0);\n"
      "  localparam int BL = DL + 1;\n"
      "endclass\n"
      "class N #(type T);\n"
      "  localparam T X = 5;\n"
      "endclass\n"
      "module m;\n"
      "  localparam int K = 5;\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14;\n"
      "  int r15, r16, r17, r18, r19, r20, r21, r22, r23, r24;\n"
      "  initial begin\n"
      "    r1 = O#()::OT; r2 = O#(bit [5:0])::OT; r3 = O#(byte)::OT;\n"
      "    r4 = O#(.T(bit [2:0]))::OT; r5 = O#()::OD;\n"
      "    r6 = O#(bit [2:0])::OD; r7 = O#(logic [3:0], 6)::OU;\n"
      "    r8 = O#()::OU; r9 = O#()::OV; r10 = O#(bit [5:0])::OV;\n"
      "    r11 = O#()::OP; r12 = O#(bit [2:0])::OP; r13 = P#()::PX;\n"
      "    r14 = P#(.T(bit [1:0]))::PX; r15 = E#()::V;\n"
      "    r16 = E#(bit [5:0])::V; r17 = E#(bit [5:0], 200)::V;\n"
      "    r18 = E#(byte, 200)::V + 100; r19 = D#(100)::DL;\n"
      "    r20 = D#(100)::BL; r21 = N#(bit [1:0])::X;\n"
      "    r22 = O#(logic [K:0])::OT; r23 = E#(logic [K:0], 200)::V;\n"
      "    r24 = E#(bit [K:0])::V;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  LowerRunAndCheck(
      f, design,
      {{"r1", 4u},    {"r2", 36u},  {"r3", 100u}, {"r4", 4u},   {"r5", 232u},
       {"r6", 40u},   {"r7", 36u},  {"r8", 4u},   {"r9", 4u},   {"r10", 36u},
       {"r11", 232u}, {"r12", 40u}, {"r13", 44u}, {"r14", 44u}, {"r15", 4u},
       {"r16", 36u},  {"r17", 8u},  {"r18", 44u}, {"r19", 4u},  {"r20", 5u},
       {"r21", 1u},   {"r22", 36u}, {"r23", 8u},  {"r24", 36u}});
}

TEST(ParameterizedScopeResolutionSim,
     DISABLED_SpecializationParameterWithoutDefaultIsAConstantEverywhere) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Z #(int P); parameter int K = 2; localparam int N = P * 2; "
      "endclass\n"
      "class VN #(int a, int size); localparam int N = size * 2 + a; endclass\n"
      "class TD #(type T = int, int size = 1); parameter int K = 2; localparam "
      "int N = size * 2; endclass\n"
      "class TN #(type T, int size); parameter int K = 2; localparam int N = "
      "size * 2; endclass\n"
      "localparam int U1 = Z#(3)::N;\n"
      "package pk;\n"
      "  class PZ #(int P); localparam int N = P * 2; endclass\n"
      "  localparam int P1 = PZ#(3)::N;\n"
      "endpackage\n"
      "class HC;\n"
      "  localparam int H1 = Z#(3)::N;\n"
      "endclass\n"
      "interface ifc;\n"
      "  localparam int I1 = Z#(3)::N;\n"
      "endinterface\n"
      "module sub #(parameter int PV = Z#(3)::P);\n"
      "endmodule\n"
      "module top;\n"
      "  ifc i();\n"
      "  sub s();\n"
      "  localparam int A1 = Z#(3)::P;\n"
      "  localparam int A2 = Z#(3)::N;\n"
      "  localparam int A3 = Z#(.P(5))::N;\n"
      "  localparam int A4 = VN#(1, 4)::N;\n"
      "  localparam int A5 = TD#(byte, 4)::K;\n"
      "  localparam int A6 = TD#(byte, 4)::N;\n"
      "  localparam int A7 = TN#(byte, 4)::K;\n"
      "  localparam int A8 = TN#(byte, 4)::N;\n"
      "  localparam int A9 = TN#(byte, 4)::size;\n"
      "  if (1) begin : g\n"
      "    localparam int G1 = Z#(3)::N;\n"
      "  end\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, "
      "r15;\n"
      "  initial begin\n"
      "    r1 = A1; r2 = A2; r3 = A3; r4 = A4; r5 = A5; r6 = A6; r7 = A7; r8 = "
      "A8; r9 = A9;\n"
      "    r10 = U1; r11 = pk::P1; r12 = HC::H1; r13 = i.I1; r14 = s.PV; r15 = "
      "g.G1;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 3u},
                    {"r2", 6u},
                    {"r3", 10u},
                    {"r4", 9u},
                    {"r5", 2u},
                    {"r6", 8u},
                    {"r7", 2u},
                    {"r8", 8u},
                    {"r9", 4u},
                    {"r10", 6u},
                    {"r11", 6u},
                    {"r12", 6u},
                    {"r13", 6u},
                    {"r14", 3u},
                    {"r15", 6u}});
}

TEST(ParameterizedScopeResolutionSim,
     DISABLED_MemberIsReachedThroughASpecializationsStaticHandle) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C; int x = 7; endclass\n"
      "class S #(int N = 1); static C s; endclass\n"
      "module m;\n"
      "  C o;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    o = new;\n"
      "    S#(2)::s = o;\n"
      "    r1 = S#(2)::s.x;\n"
      "    S#(2)::s.x = 9;\n"
      "    r2 = o.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 7u}, {"r2", 9u}});
}

TEST(ParameterizedScopeResolutionSim,
     SpecializationsStaticHandleCopiedToALocalReachesItsObject) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C; int x = 7; endclass\n"
      "class S #(int N = 1); static C s; endclass\n"
      "class T; static C s; endclass\n"
      "module m;\n"
      "  C o, l;\n"
      "  int r1, r2, r3;\n"
      "  initial begin\n"
      "    o = new;\n"
      "    S#(2)::s = o;\n"
      "    l = S#(2)::s;\n"
      "    r1 = l.x;\n"
      "    T::s = o;\n"
      "    r2 = T::s.x;\n"
      "    T::s.x = 9;\n"
      "    r3 = o.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 7u}, {"r2", 7u}, {"r3", 9u}});
}

TEST(ParameterizedScopeResolutionSim,
     StaticPropertyWrittenBehindAPackageIsTheSpecializations) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  class C #(type T = int);\n"
      "    static int s;\n"
      "    static int t;\n"
      "    static function int get(); return s; endfunction\n"
      "  endclass\n"
      "endpackage\n"
      "module m;\n"
      "  int r1, r2, r3, r4, r5;\n"
      "  initial begin\n"
      "    p::C#(byte)::s = 3;\n"
      "    p::C#(byte)::s++;\n"
      "    p::C#(byte)::t <= 6;\n"
      "    p::C#(int)::s = 9;\n"
      "    #1;\n"
      "    r1 = p::C#(byte)::s;\n"
      "    r2 = p::C#(byte)::get();\n"
      "    r3 = p::C#(byte)::t;\n"
      "    r4 = p::C#(int)::s;\n"
      "    r5 = p::C#(int)::t;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(
      f, design, {{"r1", 4u}, {"r2", 4u}, {"r3", 6u}, {"r4", 9u}, {"r5", 0u}});
}

struct TaskEnablePlace {
  std::string_view open;
  std::string_view run_open;
  std::string_view run_close;
  std::string_view close;
};

constexpr std::string_view kTask = "task automatic run();\n";
constexpr std::string_view kEndTask = "endtask\n";

constexpr TaskEnablePlace kTaskEnablePlaces[] = {
    {"module top;\n", kTask, kEndTask, "initial run();\nendmodule\n"},
    {"interface itf;\n", kTask, kEndTask,
     "initial run();\nendinterface\nmodule top; itf i(); endmodule\n"},
    {"program p;\n", kTask, kEndTask,
     "initial run();\nendprogram\nmodule top; p i(); endmodule\n"},
    {"module top;\nif (1) begin : b\n", kTask, kEndTask,
     "initial run();\nend\nendmodule\n"},
    {"", "class R;\nstatic task run();\n", "endtask\nendclass\n",
     "module top; initial R::run(); endmodule\n"},
    {"package q;\n", kTask, kEndTask,
     "endpackage\nmodule top; import q::*; initial run(); endmodule\n"},
    {"", kTask, kEndTask, "module top; initial run(); endmodule\n"},
};

TEST(ParameterizedScopeResolutionSim,
     StaticTaskEnabledThroughASpecializationRunsThatSpecializations) {
  for (const TaskEnablePlace& place : kTaskEnablePlaces) {
    std::string text(
        "package pk;\n"
        "  class X #(type T = int);\n"
        "    static task tk(output int o); T v; o = $bits(v); endtask\n"
        "  endclass\n"
        "endpackage\n");
    text.append(place.open);
    text.append(
        "class X #(type T = int);\n"
        "  static int s;\n"
        "  static task tk(output int o); T v; o = $bits(v); s = 4; endtask\n"
        "  static task tw(output int o); T v; #1 o = $bits(v); endtask\n"
        "endclass\n"
        "class Y #(type U = int) extends X #(U); endclass\n"
        "class Z #(int W = 1);\n"
        "  static task tk(output int o); o = W; endtask\n"
        "endclass\n"
        "logic [6:0] n;\n");
    text.append(place.run_open);
    text.append(
        "  int a, b, c, d, e, g, h;\n"
        "  X#(byte)::tk(a);\n"
        "  Z#(3)::tk(b);\n"
        "  Z#(.W(3))::tk(c);\n"
        "  pk::X#(byte)::tk(d);\n"
        "  Y#(shortint)::tk(e);\n"
        "  X#(byte)::tw(g);\n"
        "  X#(type(n))::tk(h);\n"
        "  $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", a, b, c, d, "
        "e,\n"
        "           g, h, X#(byte)::s, X#(shortint)::s, X#(int)::s);\n");
    text.append(place.run_close).append(place.close);
    SCOPED_TRACE(text);
    SimFixture f;
    EXPECT_EQ(RunCapture(text, f), "8 3 3 8 16 8 7 4 4 0\n");
  }
}

TEST(ParameterizedScopeResolutionSim,
     InheritedStaticFunctionRunsAsTheBaseSpecializations) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class B; static function int f(); return 3; endfunction "
                 "endclass\n"
                 "class D extends B; endclass\n"
                 "class X #(type T = int);\n"
                 "  static int s;\n"
                 "  static function int w(); T v; s = 4; return $bits(v); "
                 "endfunction\n"
                 "endclass\n"
                 "class Y #(type U = int) extends X #(U); endclass\n"
                 "module top;\n"
                 "  int a, b;\n"
                 "  initial begin\n"
                 "    a = D::f();\n"
                 "    b = Y#(shortint)::w();\n"
                 "    $display(\"%0d %0d %0d %0d\", a, b, X#(shortint)::s,\n"
                 "             X#(int)::s);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3 16 4 0\n");
}

TEST(ParameterizedScopeResolutionSim,
     AParameterTypedByATypeReferenceOrALaterTypedefTakesItsWidth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class W #(type T = type(logic [2:0]), T V = 13);\n"
                       "endclass\n"
                       "class C #(int K = 0);\n"
                       "  typedef bit [7:0] a_t;\n"
                       "  typedef bit [2:0] b_t;\n"
                       "  localparam b_t L = 13;\n"
                       "endclass\n"
                       "module m;\n"
                       "  initial $display(\"%0d %0d %0d %0d\", W#()::V, "
                       "W#(.V(14))::V, C#()::L, C#(1)::L);\n"
                       "endmodule\n",
                       f),
            "5 6 5 5\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
