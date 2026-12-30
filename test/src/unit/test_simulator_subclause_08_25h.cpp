#include <gtest/gtest.h>

#include <span>
#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct Design {
  std::string source;
  std::string output;
};

void ExpectOutputs(std::span<const Design> designs) {
  for (const Design& design : designs) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(OwnTypeParameterSim, AnArgumentNamedLikeATypeOfTheClassIsTheOuterType) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "class G #(type P = int);\n"
       "  class T;\n"
       "    int x = 5;\n"
       "  endclass\n"
       "  P v;\n"
       "  T w;\n"
       "  function new();\n"
       "    w = new;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, g.w.x);\n"
       "  end\n"
       "endmodule\n",
       "7 5\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type P = int);\n"
       "  localparam type T = logic [1:0];\n"
       "  P v;\n"
       "  T w;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    g.w = '1;\n"
       "    $display(\"%0d %0d\", g.v, g.w);\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type P = int);\n"
       "  static function void show();\n"
       "    typedef logic [1:0] T;\n"
       "    P v;\n"
       "    T w;\n"
       "    v = '1;\n"
       "    w = '1;\n"
       "    $display(\"%0d %0d\", v, w);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial G#(T)::show();\n"
       "endmodule\n",
       "7 3\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type P = int);\n"
       "  typedef logic [1:0] T;\n"
       "  P v;\n"
       "  T w;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    g.w = '1;\n"
       "    $display(\"%0d %0d\", g.v, g.w);\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"class H;\n"
       "  typedef logic [2:0] t;\n"
       "endclass\n"
       "class G #(type H = int);\n"
       "  H v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(H::t) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d\", g.v);\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type P = int);\n"
       "  P v;\n"
       "endclass\n"
       "class E extends G #(T);\n"
       "  typedef logic [1:0] T;\n"
       "  T w;\n"
       "endclass\n"
       "module top;\n"
       "  E g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    g.w = '1;\n"
       "    $display(\"%0d %0d\", g.v, g.w);\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "typedef T Tz;\n"
       "typedef U Uz;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "module top;\n"
       "  C #(Uz, Tz) c = new;\n"
       "  initial begin\n"
       "    c.a = '1;\n"
       "    c.b = '1;\n"
       "    $display(\"%0d %0d\", c.a, c.b);\n"
       "  end\n"
       "endmodule\n",
       "63 7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "typedef struct packed {\n"
       "  T m;\n"
       "  logic n;\n"
       "} S;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "module top;\n"
       "  C #(S, T) c = new;\n"
       "  initial begin\n"
       "    c.a.m = '1;\n"
       "    c.b = '1;\n"
       "    $display(\"%0d %0d %0d\", c.a.m, c.b, $bits(c.a));\n"
       "  end\n"
       "endmodule\n",
       "7 7 4\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, ARangeInTheArgumentReadsTheOuterType) {
  const Design kDesigns[] = {
      {"class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  typedef logic [2:0] T;\n"
       "  G #(logic [$bits(T)-1:0]) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"package p;\n"
       "  typedef logic [2:0] T;\n"
       "endpackage\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  import p::T;\n"
       "  G #(logic [$bits(T)-1:0]) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "module top;\n"
       "  C #(logic [$bits(U)-1:0], T) c = new;\n"
       "  initial begin\n"
       "    c.a = '1;\n"
       "    c.b = '1;\n"
       "    $display(\"%0d %0d\", c.a, c.b);\n"
       "  end\n"
       "endmodule\n",
       "63 7\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(logic [$bits(T)-1:0]) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, OneTypeIsOneSpecializationWhateverNamesIt) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] Z;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(Z) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"typedef logic [2:0] T;\n"
       "typedef T Z;\n"
       "class G #(type T = int);\n"
       "  static int n = 0;\n"
       "endclass\n"
       "module top;\n"
       "  initial begin\n"
       "    G#(T)::n++;\n"
       "    $display(\"%0d\", G#(Z)::n);\n"
       "  end\n"
       "endmodule\n",
       "1\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  C #(T, U) d = new;\n"
       "  initial begin\n"
       "    c.a = '1;\n"
       "    c.b = '1;\n"
       "    d.a = '1;\n"
       "    d.b = '1;\n"
       "    $display(\"%0d %0d %0d %0d\", c.a, c.b, d.a, d.b);\n"
       "  end\n"
       "endmodule\n",
       "63 7 7 63\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "typedef G #(T) GT;\n"
       "module top;\n"
       "  GT g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, DISABLED_AnEnumerationHasItsMethods) {
  const Design kDesigns[] = {
      {"typedef enum logic [2:0] {A = 1, B = 5} T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = B;\n"
       "    $display(\"%s %0d\", g.v.name(), g.v);\n"
       "  end\n"
       "endmodule\n",
       "B 5\n"},
      {"typedef enum { A0, A1 } T;\n"
       "typedef enum { B0 = 7, B1 = 9 } U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "  function void start();\n"
       "    a = a.first();\n"
       "    b = b.first();\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial begin\n"
       "    c.start();\n"
       "    $display(\"%s %s\", c.a.name(), c.b.name());\n"
       "  end\n"
       "endmodule\n",
       "B0 A0\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, DISABLED_AConstantReadsASpecialization) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  localparam int A = $bits(T);\n"
       "  localparam int B = $bits(U);\n"
       "endclass\n"
       "module top;\n"
       "  localparam int A = C#(U, T)::A;\n"
       "  localparam int B = C#(U, T)::B;\n"
       "  initial $display(\"%0d %0d\", A, B);\n"
       "endmodule\n",
       "6 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim,
     DISABLED_AModulesTypeStandsBesideTheUnitsAndAPackages) {
  const Design kDesigns[] = {
      {"typedef logic [1:0] T;\n"
       "class G #(type P = int);\n"
       "  P v;\n"
       "  T w;\n"
       "endclass\n"
       "module top;\n"
       "  typedef logic [2:0] T;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    g.w = '1;\n"
       "    $display(\"%0d %0d\", g.v, g.w);\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"package p;\n"
       "  typedef logic [1:0] T;\n"
       "  class G #(type P = int);\n"
       "    P v;\n"
       "    T w;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] T;\n"
       "  p::G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    g.w = '1;\n"
       "    $display(\"%0d %0d\", g.v, g.w);\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim,
     DISABLED_AnArgumentNamedLikeATypedefOfTheBaseIsTheOuterType) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "class B;\n"
       "  typedef logic [1:0] T;\n"
       "endclass\n"
       "class G #(type P = int) extends B;\n"
       "  P v;\n"
       "  T w;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    g.w = '1;\n"
       "    $display(\"%0d %0d\", g.v, g.w);\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, ATypeOfABlockOrASubroutineIsTheArgument) {
  const Design kDesigns[] = {
      {"class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  initial begin\n"
       "    typedef logic [2:0] T;\n"
       "    G #(T) g;\n"
       "    g = new;\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  function automatic int f();\n"
       "    typedef logic [2:0] T;\n"
       "    G #(T) g;\n"
       "    g = new;\n"
       "    g.v = '1;\n"
       "    return g.v;\n"
       "  endfunction\n"
       "  initial $display(\"%0d\", f());\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, DISABLED_ATypedefOfTheParameterIsGivenOn) {
  const Design kDesigns[] = {
      {"typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "class H #(type T = int);\n"
       "  typedef T U;\n"
       "  C #(U, int) c = new;\n"
       "endclass\n"
       "module top;\n"
       "  H #(U) h = new;\n"
       "  initial begin\n"
       "    h.c.a = '1;\n"
       "    h.c.b = '1;\n"
       "    $display(\"%0d %0d\", h.c.a, h.c.b);\n"
       "  end\n"
       "endmodule\n",
       "63 -1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, DISABLED_ACastAndAResultHaveTheArgumentsType) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  function int to_t(int n);\n"
       "    return T'(n);\n"
       "  endfunction\n"
       "  function int to_u(int n);\n"
       "    return U'(n);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial $display(\"%0d %0d\", c.to_t(255), c.to_u(255));\n"
       "endmodule\n",
       "63 7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  static function int t_of(int n);\n"
       "    return T'(n);\n"
       "  endfunction\n"
       "  static function int u_of(int n);\n"
       "    return U'(n);\n"
       "  endfunction\n"
       "endclass\n"
       "class D #(type T = int, type U = int);\n"
       "  function int first();\n"
       "    return C#(U, T)::t_of(255);\n"
       "  endfunction\n"
       "  function int second();\n"
       "    return C#(U, T)::u_of(255);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  D #(U, T) d = new;\n"
       "  initial $display(\"%0d %0d\", d.first(), d.second());\n"
       "endmodule\n",
       "7 63\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  rand int a;\n"
       "  rand int b;\n"
       "  constraint full { a == int'(T'(255)); b == int'(U'(255)); }\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  int done;\n"
       "  initial begin\n"
       "    done = c.randomize();\n"
       "    $display(\"%0d %0d %0d\", done, c.a, c.b);\n"
       "  end\n"
       "endmodule\n",
       "1 63 7\n"},
      {"typedef real T;\n"
       "typedef int U;\n"
       "class C #(type T = int, type U = int);\n"
       "  function U half(T n);\n"
       "    return n / 2.0;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial $display(\"%g\", c.half(2.6));\n"
       "endmodule\n",
       "1.5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, DISABLED_AnEnumerationIsBasedOnTheArgument) {
  const Design kDesigns[] = {
      {"typedef byte T;\n"
       "typedef shortint U;\n"
       "class C #(type T = int);\n"
       "  typedef enum T { MANY = 300 } e_t;\n"
       "  e_t e = MANY;\n"
       "endclass\n"
       "module top;\n"
       "  C #(U) c = new;\n"
       "  initial $display(\"%0d %0d\", c.e, $bits(c.e));\n"
       "endmodule\n",
       "300 16\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, DISABLED_QueriesOfTheTypes) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  function int t_bits();\n"
       "    return $bits(T);\n"
       "  endfunction\n"
       "  function int u_high();\n"
       "    return $high(U);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial $display(\"%0d %0d\", c.t_bits(), c.u_high());\n"
       "endmodule\n",
       "6 2\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim,
     DISABLED_AStructureInsideAPropertysStructureHasTheArguments) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  struct {\n"
       "    struct {\n"
       "      T a;\n"
       "      U b;\n"
       "    } inner;\n"
       "    T c;\n"
       "  } s;\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial begin\n"
       "    c.s.inner.a = '1;\n"
       "    c.s.inner.b = '1;\n"
       "    c.s.c = '1;\n"
       "    $display(\"%0d %0d %0d\", c.s.inner.a, c.s.inner.b, c.s.c);\n"
       "  end\n"
       "endmodule\n",
       "63 7 63\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim,
     DISABLED_APropertyOrALocalIsNamedThroughAClassGivenTheArgument) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class H #(type T = int);\n"
       "  typedef T t;\n"
       "endclass\n"
       "class C #(type T = int, type U = int);\n"
       "  H #(T)::t a;\n"
       "  H #(.T(U))::t b;\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial begin\n"
       "    c.a = '1;\n"
       "    c.b = '1;\n"
       "    $display(\"%0d %0d\", c.a, c.b);\n"
       "  end\n"
       "endmodule\n",
       "63 7\n"},
      {"package pk;\n"
       "  class K #(type T = int);\n"
       "    typedef T t;\n"
       "  endclass\n"
       "endpackage\n"
       "typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  static function void show();\n"
       "    pk::K #(.T(T))::t c;\n"
       "    c = '1;\n"
       "    $display(\"%0d\", c);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial C #(U, T)::show();\n"
       "endmodule\n",
       "63\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim,
     DISABLED_APathLeadsThroughTheParameterToANestedClass) {
  const Design kDesigns[] = {
      {"class A;\n"
       "  class M;\n"
       "    typedef logic [4:0] t;\n"
       "  endclass\n"
       "endclass\n"
       "class T;\n"
       "  class M;\n"
       "    typedef logic [1:0] t;\n"
       "  endclass\n"
       "endclass\n"
       "class C #(type T = A);\n"
       "  typedef T::M::t t;\n"
       "  t v;\n"
       "endclass\n"
       "module top;\n"
       "  C #(A) a = new;\n"
       "  C #(T) b = new;\n"
       "  initial begin\n"
       "    a.v = '1;\n"
       "    b.v = '1;\n"
       "    $display(\"%0d %0d\", a.v, b.v);\n"
       "  end\n"
       "endmodule\n",
       "31 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ClassHandleNameSim,
     AHandleIsKeptWhereItsClassIsNamedBeforeItsDeclaration) {
  const Design kDesigns[] = {
      {"class X #(type T = int); T q [$]; endclass\n"
       "typedef class L;\n"
       "typedef L early_t;\n"
       "class FromUnit extends X #(L); endclass\n"
       "class L; endclass\n"
       "typedef L late_t;\n"
       "class O;\n"
       "  typedef class N;\n"
       "  class I extends X #(N); endclass\n"
       "  class N; endclass\n"
       "  N n = new;\n"
       "  I i = new;\n"
       "  function bit kept();\n"
       "    N r;\n"
       "    i.q.push_back(n);\n"
       "    r = i.q[0];\n"
       "    return r == n;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  typedef class M;\n"
       "  class FromModule extends X #(M); endclass\n"
       "  class M; endclass\n"
       "  L first = new;\n"
       "  L l = new;\n"
       "  M m = new;\n"
       "  FromUnit u = new;\n"
       "  FromModule w = new;\n"
       "  O o = new;\n"
       "  X #(early_t) e = new;\n"
       "  X #(late_t) t = new;\n"
       "  L r, r2;\n"
       "  M s;\n"
       "  if (1) begin : b\n"
       "    typedef class G;\n"
       "    class FromBlock extends X #(G); endclass\n"
       "    class G; endclass\n"
       "    typedef L block_t;\n"
       "    G k = new;\n"
       "    FromBlock f = new;\n"
       "    X #(block_t) x = new;\n"
       "    G c;\n"
       "    L d;\n"
       "    initial begin\n"
       "      #1 f.q.push_back(k);\n"
       "      c = f.q[0];\n"
       "      x.q.push_back(l);\n"
       "      d = x.q[0];\n"
       "      $display(\"%b %b\", c == k, d == l);\n"
       "    end\n"
       "  end\n"
       "  initial begin\n"
       "    u.q.push_back(l);\n"
       "    r = u.q[0];\n"
       "    w.q.push_back(m);\n"
       "    s = w.q[0];\n"
       "    $display(\"%b %b %b\", r == l, s == m, o.kept());\n"
       "    e.q.push_back(l);\n"
       "    r = e.q[0];\n"
       "    t.q.push_back(l);\n"
       "    r2 = t.q[0];\n"
       "    $display(\"%b %b\", r == l, r2 == l);\n"
       "  end\n"
       "endmodule\n",
       "1 1 1\n"
       "1 1\n"
       "1 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ClassHandleNameSim, AHandleIsKeptWhereABlockOrASubroutineNamesItsClass) {
  const Design kDesigns[] = {
      {"class K; endclass\n"
       "class X #(type T = int); T v; T q [$]; endclass\n"
       "module top;\n"
       "  K first = new;\n"
       "  K k = new;\n"
       "  function automatic void in_function();\n"
       "    typedef K k_t;\n"
       "    typedef int i_t;\n"
       "    X #(k_t) x = new;\n"
       "    X #(i_t) i = new;\n"
       "    K r;\n"
       "    x.q.push_back(k);\n"
       "    r = x.q[0];\n"
       "    i.q.push_back(-3);\n"
       "    $display(\"%b %0d %0d\", r == k, i.q[0], $bits(i.q));\n"
       "  endfunction\n"
       "  initial begin\n"
       "    typedef K k_t;\n"
       "    typedef int i_t;\n"
       "    typedef X #(k_t) xk_t;\n"
       "    typedef X #(i_t) xi_t;\n"
       "    automatic X #(k_t) x = new;\n"
       "    automatic X #(.T(k_t)) n = new;\n"
       "    automatic xk_t y = new;\n"
       "    automatic X #(X #(k_t)) z = new;\n"
       "    automatic X #(i_t) i = new;\n"
       "    automatic xi_t j = new;\n"
       "    K a, b, c, d;\n"
       "    x.q.push_back(k);\n"
       "    a = x.q[0];\n"
       "    n.q.push_back(k);\n"
       "    b = n.q[0];\n"
       "    y.q.push_back(k);\n"
       "    c = y.q[0];\n"
       "    z.v = new;\n"
       "    z.v.q.push_back(k);\n"
       "    d = z.v.q[0];\n"
       "    $display(\"%b %b %b %b\", a == k, b == k, c == k, d == k);\n"
       "    i.q.push_back(-1);\n"
       "    $display(\"%0d %0d\", i.q[0], $bits(i.q));\n"
       "    j.q.push_back(-2);\n"
       "    $display(\"%0d %0d\", j.q[0], $bits(j.q));\n"
       "    in_function();\n"
       "  end\n"
       "endmodule\n",
       "1 1 1 1\n"
       "-1 32\n"
       "-2 32\n"
       "1 -3 32\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ClassHandleNameSim, AHandleIsKeptUnderANameGivenBeforeItsClassIsDeclared) {
  const Design kDesigns[] = {
      {"typedef class L;\n"
       "typedef L early_t;\n"
       "typedef early_t again_t;\n"
       "class Box;\n"
       "  early_t p;\n"
       "  early_t q [$];\n"
       "  early_t d [];\n"
       "  early_t a [int];\n"
       "  early_t f [2];\n"
       "  static early_t s;\n"
       "  again_t g;\n"
       "endclass\n"
       "class L;\n"
       "  int x = 7;\n"
       "endclass\n"
       "typedef struct { early_t h; int i; } st;\n"
       "typedef struct { again_t h; byte n; } st2;\n"
       "module top;\n"
       "  L first = new;\n"
       "  L l = new;\n"
       "  Box b = new;\n"
       "  early_t v;\n"
       "  again_t w;\n"
       "  early_t mq [$];\n"
       "  early_t md [];\n"
       "  early_t ma [string];\n"
       "  early_t mf [2];\n"
       "  st s;\n"
       "  st2 s2;\n"
       "  st sq [$];\n"
       "  function automatic early_t give(early_t e);\n"
       "    return e;\n"
       "  endfunction\n"
       "  function automatic again_t give_on(again_t e);\n"
       "    automatic again_t t = e;\n"
       "    return t;\n"
       "  endfunction\n"
       "  initial begin\n"
       "    v = l;\n"
       "    w = l;\n"
       "    mq.push_back(l);\n"
       "    md = new[2];\n"
       "    md[1] = l;\n"
       "    ma[\"k\"] = l;\n"
       "    mf[1] = l;\n"
       "    $display(\"variables %b %b %b %b %b %b\", v == l, w == l, mq[0] == "
       "l,\n"
       "             md[1] == l, ma[\"k\"] == l, mf[1] == l);\n"
       "    s.h = l;\n"
       "    s2.h = l;\n"
       "    sq.push_back(s);\n"
       "    $display(\"structures %b %b %b\", s.h == l, s2.h == l, sq[0].h == "
       "l);\n"
       "    b.p = l;\n"
       "    b.q.push_back(l);\n"
       "    b.d = new[1];\n"
       "    b.d[0] = l;\n"
       "    b.a[4] = l;\n"
       "    b.f[1] = l;\n"
       "    Box::s = l;\n"
       "    b.g = l;\n"
       "    $display(\"properties %b %b %b %b %b %b %b\", b.p == l, b.q[0] == "
       "l,\n"
       "             b.d[0] == l, b.a[4] == l, b.f[1] == l, Box::s == l, b.g "
       "== l);\n"
       "    $display(\"functions %b %b\", give(l) == l, give_on(l) == l);\n"
       "    begin\n"
       "      automatic early_t t = l;\n"
       "      automatic st u;\n"
       "      u.h = l;\n"
       "      $display(\"automatic %b %b\", t == l, u.h == l);\n"
       "    end\n"
       "    v = null;\n"
       "    v <= l;\n"
       "    #1 $display(\"nonblocking %b\", v == l);\n"
       "  end\n"
       "endmodule\n",
       "variables 1 1 1 1 1 1\n"
       "structures 1 1 1\n"
       "properties 1 1 1 1 1 1 1\n"
       "functions 1 1\n"
       "automatic 1 1\n"
       "nonblocking 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ClassHandleNameSim, AnArgumentThatIsNoLocalNameOfAClassKeepsItsType) {
  const Design kDesigns[] = {
      {"package p;\n"
       "  typedef logic [2:0] n_t;\n"
       "endpackage\n"
       "class K;\n"
       "endclass\n"
       "class X #(type T = int);\n"
       "  T v;\n"
       "  int n;\n"
       "endclass\n"
       "module top;\n"
       "  typedef logic [1:0] n_t;\n"
       "  K k = new;\n"
       "  initial begin\n"
       "    typedef byte bytes_t [5];\n"
       "    typedef logic [3:0] n_t;\n"
       "    typedef K k_t;\n"
       "    automatic X #(bytes_t) a = new;\n"
       "    automatic X #(p::n_t) s = new;\n"
       "    automatic X #(n_t) t = new;\n"
       "    automatic X #(k_t) h = new;\n"
       "    a.n = 5;\n"
       "    h.v = k;\n"
       "    $display(\"%0d %b\", a.n, h.v == k);\n"
       "    s.v = '1;\n"
       "    t.v = 4'd6;\n"
       "    $display(\"%0d %0d\", s.v, t.v);\n"
       "    s.n = 3;\n"
       "    $display(\"%0d %b\", s.n, h.n == 0);\n"
       "  end\n"
       "endmodule\n",
       "5 1\n"
       "7 6\n"
       "3 1\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
