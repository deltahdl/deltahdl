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

TEST(OwnTypeParameterSim, DISABLED_ATypeOfABlockOrASubroutineIsTheArgument) {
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

}  // namespace
