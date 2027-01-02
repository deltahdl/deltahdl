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

TEST(OwnTypeParameterSim, AnArgumentNamedLikeItsParameterIsTheOuterType) {
  const Design kDesigns[] = {
      {"typedef enum logic [2:0] {\n"
       "  A = 1,\n"
       "  B = 5\n"
       "} T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  T w = B;\n"
       "  initial begin\n"
       "    g.v = B;\n"
       "    $display(\"%0d %0d %0d\", g.v, $bits(g.v), w == g.v);\n"
       "  end\n"
       "endmodule\n",
       "5 3 1\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"typedef string T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = \"ab\";\n"
       "    $display(\"%s %0d\", g.v, g.v.len());\n"
       "  end\n"
       "endmodule\n",
       "ab 2\n"},
      {"typedef real T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = 2.5;\n"
       "    $display(\"%0.1f\", g.v);\n"
       "  end\n"
       "endmodule\n",
       "2.5\n"},
      {"typedef struct packed { logic [2:0] a; logic [4:0] b; } T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v.a = 2;\n"
       "    g.v.b = '1;\n"
       "    $display(\"%0d %0d %0d\", g.v.a, g.v.b, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "2 31 8\n"},
      {"typedef struct { int a; string s; } T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v.a = 4;\n"
       "    g.v.s = \"x\";\n"
       "    $display(\"%0d %s\", g.v.a, g.v.s);\n"
       "  end\n"
       "endmodule\n",
       "4 x\n"},
      {"class T;\n"
       "  int x = 5;\n"
       "endclass\n"
       "class G #(type T);\n"
       "  T v;\n"
       "  function new();\n"
       "    v = new;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial $display(\"%0d\", g.v.x);\n"
       "endmodule\n",
       "5\n"},
      {"typedef int T [3];\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v[2] = 4;\n"
       "    $display(\"%0d %0d\", $size(g.v), g.v[2]);\n"
       "  end\n"
       "endmodule\n",
       "3 4\n"},
      {"typedef int T [$];\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v.push_back(4);\n"
       "    $display(\"%0d %0d\", g.v.size(), g.v[0]);\n"
       "  end\n"
       "endmodule\n",
       "1 4\n"},
      {"typedef bit signed [3:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = 4'b1x11;\n"
       "    $display(\"%0d\", g.v);\n"
       "  end\n"
       "endmodule\n",
       "-5\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(struct packed { T a; logic b; }) g = new;\n"
       "  initial begin\n"
       "    g.v.a = '1;\n"
       "    $display(\"%0d %0d\", $bits(g.v), g.v.a);\n"
       "  end\n"
       "endmodule\n",
       "4 7\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T [1:0]) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "63 6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, ExchangedNamesGiveEachParameterItsArgument) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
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
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "module top;\n"
       "  C #(.U(T), .T(U)) c = new;\n"
       "  initial begin\n"
       "    c.a = '1;\n"
       "    c.b = '1;\n"
       "    $display(\"%0d %0d\", c.a, c.b);\n"
       "  end\n"
       "endmodule\n",
       "63 7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "typedef logic [8:0] V;\n"
       "class C #(type T = int, type U = int, type V = int);\n"
       "  T a;\n"
       "  U b;\n"
       "  V c;\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, V, T) o = new;\n"
       "  initial begin\n"
       "    o.a = '1;\n"
       "    o.b = '1;\n"
       "    o.c = '1;\n"
       "    $display(\"%0d %0d %0d\", o.a, o.b, o.c);\n"
       "  end\n"
       "endmodule\n",
       "63 511 7\n"},
      {"typedef logic [2:0] T;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "module top;\n"
       "  C #(int, T) c = new;\n"
       "  initial begin\n"
       "    c.a = '1;\n"
       "    c.b = '1;\n"
       "    $display(\"%0d %0d\", c.a, c.b);\n"
       "  end\n"
       "endmodule\n",
       "-1 7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class G #(type T = int, type U = int);\n"
       "  static function int t_bits();\n"
       "    T v;\n"
       "    return $bits(v);\n"
       "  endfunction\n"
       "  static function int u_bits();\n"
       "    U v;\n"
       "    return $bits(v);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  int a, b, c;\n"
       "  initial begin\n"
       "    a = G #(.T(), .U(T))::t_bits();\n"
       "    b = G #(.T(), .U(T))::u_bits();\n"
       "    c = G #(.T(U))::t_bits();\n"
       "    $display(\"%0d %0d %0d\", a, b, c);\n"
       "  end\n"
       "endmodule\n",
       "32 3 6\n"},
      {"class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "class H;\n"
       "  typedef logic [2:0] T;\n"
       "  typedef logic [5:0] U;\n"
       "  C #(U, T) c = new;\n"
       "endclass\n"
       "module top;\n"
       "  H h = new;\n"
       "  initial begin\n"
       "    h.c.a = '1;\n"
       "    h.c.b = '1;\n"
       "    $display(\"%0d %0d\", h.c.a, h.c.b);\n"
       "  end\n"
       "endmodule\n",
       "63 7\n"},
      {"package p;\n"
       "  typedef logic [2:0] T;\n"
       "endpackage\n"
       "package q;\n"
       "  typedef logic [5:0] U;\n"
       "endpackage\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "module top;\n"
       "  C #(q::U, p::T) c = new;\n"
       "  initial begin\n"
       "    c.a = '1;\n"
       "    c.b = '1;\n"
       "    $display(\"%0d %0d\", c.a, c.b);\n"
       "  end\n"
       "endmodule\n",
       "63 7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  static function void show();\n"
       "    T a;\n"
       "    U b;\n"
       "    a = '1;\n"
       "    b = '1;\n"
       "    $display(\"%0d %0d\", a, b);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial C#(U, T)::show();\n"
       "endmodule\n",
       "63 7\n"},
      {"package p;\n"
       "typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "endpackage\n"
       "class C #(type T = int, type U = int);\n"
       "  static function void show();\n"
       "    T a;\n"
       "    U b;\n"
       "    a = '1;\n"
       "    b = '1;\n"
       "    $display(\"%0d %0d\", a, b);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  import p::*;\n"
       "  initial C#(U, T)::show();\n"
       "endmodule\n",
       "63 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, ExchangedClassesGiveEachParameterItsArgument) {
  const Design kDesigns[] = {
      {"class A;\n"
       "  int x = 5;\n"
       "endclass\n"
       "class B;\n"
       "  int y = 6;\n"
       "endclass\n"
       "class C #(type A, type B);\n"
       "  A a;\n"
       "  B b;\n"
       "  function new();\n"
       "    a = new;\n"
       "    b = new;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(B, A) c = new;\n"
       "  initial $display(\"%0d %0d\", c.a.y, c.b.x);\n"
       "endmodule\n",
       "6 5\n"},
      {"package p;\n"
       "class A;\n"
       "  int x = 5;\n"
       "endclass\n"
       "class B;\n"
       "  int y = 6;\n"
       "endclass\n"
       "endpackage\n"
       "class C #(type A, type B);\n"
       "  A a;\n"
       "  B b;\n"
       "  function new();\n"
       "    a = new;\n"
       "    b = new;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  import p::*;\n"
       "  C #(B, A) c = new;\n"
       "  initial $display(\"%0d %0d\", c.a.y, c.b.x);\n"
       "endmodule\n",
       "6 5\n"},
      {"class C #(type A, type B);\n"
       "  A a;\n"
       "  B b;\n"
       "  function new();\n"
       "    a = new;\n"
       "    b = new;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "class A;\n"
       "  int x = 5;\n"
       "endclass\n"
       "class B;\n"
       "  int y = 6;\n"
       "endclass\n"
       "  C #(B, A) c = new;\n"
       "  initial $display(\"%0d %0d\", c.a.y, c.b.x);\n"
       "endmodule\n",
       "6 5\n"},
      {"class A;\n"
       "  int x = 5;\n"
       "endclass\n"
       "class B;\n"
       "  int y = 6;\n"
       "endclass\n"
       "typedef A Az;\n"
       "typedef B Bz;\n"
       "class C #(type A, type B);\n"
       "  A a;\n"
       "  B b;\n"
       "  function new();\n"
       "    a = new;\n"
       "    b = new;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(Bz, Az) c = new;\n"
       "  initial $display(\"%0d %0d\", c.a.y, c.b.x);\n"
       "endmodule\n",
       "6 5\n"},
      {"class A;\n"
       "  int x = 5;\n"
       "endclass\n"
       "class B;\n"
       "  int y = 6;\n"
       "endclass\n"
       "class C #(type A, type B);\n"
       "  static function void show();\n"
       "    A a;\n"
       "    B b;\n"
       "    a = new;\n"
       "    b = new;\n"
       "    $display(\"%0d %0d\", a.y, b.x);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial C#(B, A)::show();\n"
       "endmodule\n",
       "6 5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, TheArgumentsTypeIsReadWhereItIsWritten) {
  const Design kDesigns[] = {
      {"class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  typedef logic [2:0] T;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  if (1) begin : b\n"
       "  typedef logic [2:0] T;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"package p;\n"
       "  typedef logic [2:0] T;\n"
       "  class G #(type T = int);\n"
       "    T v;\n"
       "  endclass\n"
       "  class H;\n"
       "    G #(T) g = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  p::H h = new;\n"
       "  initial begin\n"
       "    h.g.v = '1;\n"
       "    $display(\"%0d\", h.g.v);\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
      {"class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "class H;\n"
       "  typedef logic [2:0] T;\n"
       "  G #(T) g = new;\n"
       "endclass\n"
       "module top;\n"
       "  H h = new;\n"
       "  initial begin\n"
       "    h.g.v = '1;\n"
       "    $display(\"%0d\", h.g.v);\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "class H;\n"
       "  static function int f();\n"
       "    G #(T) g;\n"
       "    g = new;\n"
       "    g.v = '1;\n"
       "    return g.v;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial $display(\"%0d\", H::f());\n"
       "endmodule\n",
       "7\n"},
      {"interface ifc;\n"
       "  typedef logic [2:0] T;\n"
       "  class C #(type T = int);\n"
       "    T v = '1;\n"
       "  endclass\n"
       "  C #(T) c = new;\n"
       "  function int v_of();\n"
       "    return c.v;\n"
       "  endfunction\n"
       "endinterface\n"
       "module top;\n"
       "  ifc i();\n"
       "  initial $display(\"%0d\", i.v_of());\n"
       "endmodule\n",
       "7\n"},
      {"class C #(type T = int);\n"
       "  T v = '1;\n"
       "endclass\n"
       "program prg;\n"
       "  typedef logic [2:0] T;\n"
       "  C #(T) c = new;\n"
       "  initial begin\n"
       "    $display(\"%0d\", c.v);\n"
       "    $finish(0);\n"
       "  end\n"
       "endprogram\n"
       "module top;\n"
       "  prg p();\n"
       "endmodule\n",
       "7\n"},
      {"package p;\n"
       "  typedef logic [2:0] T;\n"
       "endpackage\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  import p::*;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"class G #(type P = int);\n"
       "  P v;\n"
       "endclass\n"
       "module a;\n"
       "  typedef logic [2:0] T;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $write(\"%0d\", g.v);\n"
       "  end\n"
       "endmodule\n"
       "module b;\n"
       "  typedef logic [5:0] T;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    #1 g.v = '1;\n"
       "    $display(\" %0d\", g.v);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  a x();\n"
       "  b y();\n"
       "endmodule\n",
       "7 63\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, AnArgumentIsNamedByItsPath) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #($unit::T) g = new;\n"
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
       "  G #(p::T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"class H;\n"
       "  typedef logic [2:0] T;\n"
       "endclass\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(H::T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  G #(type(T)) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n",
       "7 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, AModulesTypeParameterIsTheArgument) {
  const Design kDesigns[] = {
      {"class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "module sub #(type T = int);\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.v = '1;\n"
       "    $display(\"%0d %0d\", g.v, $bits(g.v));\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(logic [2:0]) s();\n"
       "endmodule\n",
       "7 3\n"},
      {"typedef logic [2:0] T;\n"
       "module sub #(type T = int);\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d %0d\", v, $bits(v));\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(T) s();\n"
       "endmodule\n",
       "7 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, EachInstancesOperandSizesTheArgument) {
  const Design kDesigns[] = {
      {"package pk;\n"
       "  class X #(type T = int);\n"
       "    static function int w();\n"
       "      T v;\n"
       "      return $bits(v);\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module m #(int W = 2);\n"
       "  logic [W-1:0] n;\n"
       "  function int show();\n"
       "    return pk::X#(type(n + 1'b0))::w();\n"
       "  endfunction\n"
       "endmodule\n"
       "module top;\n"
       "  m #(3) a();\n"
       "  m #(5) b();\n"
       "  initial $display(\"%0d %0d\", a.show(), b.show());\n"
       "endmodule\n",
       "3 5\n"},
      {"package pk;\n"
       "  class X #(type T = int);\n"
       "    static function int w();\n"
       "      T v;\n"
       "      return $bits(v);\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module m #(int W = 2);\n"
       "  logic [W-1:0] n;\n"
       "  function int show();\n"
       "    return pk::X#(type(n + 1'b0))::w();\n"
       "  endfunction\n"
       "endmodule\n"
       "module top;\n"
       "  m #(3) a();\n"
       "  m #(5) b();\n"
       "  m #(5) c();\n"
       "  m #(3) d();\n"
       "  initial $display(\"%0d %0d %0d %0d\", a.show(), b.show(), c.show(), "
       "d.show());\n"
       "endmodule\n",
       "3 5 5 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(NestedSpecializationSim, AMemberHasTheTypeItsModulesInstanceIsGiven) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct { int a; } u_t;
typedef struct { int a; } w_t;
module m;
  parameter type T = u_t;
  class c_t #(type P = int);
    T v;
  endclass
  typedef c_t #(int) n1_t;
  typedef c_t #(n1_t) n2_t;
  typedef c_t #(n2_t) n3_t;
  typedef c_t #(n3_t) n4_t;
  typedef c_t #(n4_t) n5_t;
  typedef c_t #(n5_t) n6_t;
  typedef c_t #(n6_t) n7_t;
  typedef c_t #(n7_t) n8_t;
  typedef c_t #(n8_t) n9_t;
  typedef c_t #(n9_t) n10_t;
  typedef c_t #(n10_t) n11_t;
  typedef c_t #(n11_t) n12_t;
  typedef c_t #(n12_t) n13_t;
  typedef c_t #(n13_t) n14_t;
  typedef c_t #(n14_t) n15_t;
  typedef c_t #(n15_t) n16_t;
  n16_t h = new;
  w_t z;
  initial begin
    z.a = 5;
    h.v = z;
    $display("%0d", h.v.a);
  end
endmodule
module t;
  m #(.T(w_t)) i ();
endmodule
)",
                       f),
            "5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StaticPropertyBehindAHandle, ThatOfAnotherSpecializationIsAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module top;
  class C #(int N = 1);
    static bit s;
  endclass
  C #(1) g;
  C #(2) h;
  assign g.s = 1'b1;
  assign h.s = 1'b0;
  initial #1 $display("%b %b", C#(1)::s, C#(2)::s);
endmodule
)",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StaticPropertyBehindAHandle, ItsBitsAreDrivenApart) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module top;
  class C;
    static bit [1:0] v;
  endclass
  C g, h;
  assign g.v[0] = 1'b1;
  assign h.v[1] = 1'b0;
  initial #1 $display("%b", C::v);
endmodule
)",
                       f),
            "01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StaticPropertyBehindAHandle, DISABLED_ThatOfALikeNamedClassIsAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module low;
  class C;
    static bit s;
  endclass
  C h;
  logic a = 1;
  always_comb h.s = a;
  initial #1 $write("%b ", h.s);
endmodule
module top;
  class C;
    static bit s;
  endclass
  C h;
  logic b = 0;
  low u();
  always_comb h.s = b;
  initial #2 $display("%b", h.s);
endmodule
)",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StaticPropertyBehindAHandle, DISABLED_ThatOfABlocksClassIsAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  class C;
    static logic s;
  endclass
  C h;
  if (1) begin : g
    class C;
      static logic s;
    endclass
    C k;
    assign k.s = 0;
  end
  assign h.s = 1;
  initial #1 $display("%b%b", h.s, g.k.s);
endmodule
)",
                       f),
            "10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypesByTheirArguments, DISABLED_RealOnesAreComparedByTheirValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  class C #(real R = 1.0);
  endclass
  C #(1.5) a;
  C #(2.5) b;
  C #(1.5) c;
  initial $display("%b %b", type(a) == type(b), type(a) == type(c));
  if (type(a) == type(c)) begin : g
    initial #1 $display("same");
  end
  else begin : h
    initial #1 $display("apart");
  end
endmodule
)",
                       f),
            "0 1\n"
            "same\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypesByTheirArguments, DISABLED_WideOnesAreComparedInAllTheirBits) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  class C #(logic [99:0] N = 0);
  endclass
  C #(100'h1_0000_0000_0000_0000_0001) a;
  C #(100'h2_0000_0000_0000_0000_0001) b;
  C #(100'h1_0000_0000_0000_0000_0001) c;
  initial $display("%b %b", type(a) == type(b), type(a) == type(c));
  if (type(a) == type(b)) begin : g
    initial #1 $display("same");
  end
  else begin : h
    initial #1 $display("apart");
  end
endmodule
)",
                       f),
            "0 1\n"
            "apart\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
