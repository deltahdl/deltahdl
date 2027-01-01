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

TEST(OwnTypeParameterSim, PropertiesHaveTheArgumentsType) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  static T v;\n"
       "endclass\n"
       "module top;\n"
       "  initial begin\n"
       "    G#(T)::v = '1;\n"
       "    $display(\"%0d\", G#(T)::v);\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T a [2];\n"
       "  T d [];\n"
       "  T q [$];\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.a[1] = 15;\n"
       "    g.d = new[1];\n"
       "    g.d[0] = 15;\n"
       "    g.q.push_back(15);\n"
       "    $display(\"%0d %0d %0d\", g.a[1], g.d[0], g.q[0]);\n"
       "  end\n"
       "endmodule\n",
       "7 7 7\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  int m [T];\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.m[9] = 4;\n"
       "    $display(\"%0d %0d\", g.m[1], g.m.num());\n"
       "  end\n"
       "endmodule\n",
       "4 1\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  int by_t [T];\n"
       "  int by_u [U];\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  logic [5:0] wide;\n"
       "  logic [2:0] narrow;\n"
       "  initial begin\n"
       "    c.by_t[255] = 1;\n"
       "    c.by_u[255] = 1;\n"
       "    void'(c.by_t.first(wide));\n"
       "    void'(c.by_u.first(narrow));\n"
       "    $display(\"%0d %0d\", wide, narrow);\n"
       "  end\n"
       "endmodule\n",
       "63 7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  struct packed { T a; U b; } p = '1;\n"
       "  struct { T a; U b; } u;\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial begin\n"
       "    c.u.a = '1;\n"
       "    c.u.b = '1;\n"
       "    $display(\"%0d %0d %0d\", c.u.a, c.p.b, $bits(c.p));\n"
       "  end\n"
       "endmodule\n",
       "63 7 9\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "typedef struct {\n"
       "  G #(T) g;\n"
       "} S;\n"
       "module top;\n"
       "  S s;\n"
       "  G #(T) q [$];\n"
       "  function int read(G #(T) g);\n"
       "    return g.v;\n"
       "  endfunction\n"
       "  initial begin\n"
       "    s.g = new;\n"
       "    s.g.v = '1;\n"
       "    q.push_back(s.g);\n"
       "    $display(\"%0d %0d %0d\", read(s.g), s.g.v, q[0].v);\n"
       "  end\n"
       "endmodule\n",
       "7 7 7\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  mailbox #(T) m = new;\n"
       "  T q [$];\n"
       "  function void put(T x);\n"
       "    void'(m.try_put(x));\n"
       "    q.push_back(x);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  T got;\n"
       "  initial begin\n"
       "    g.put(15);\n"
       "    void'(g.m.try_get(got));\n"
       "    $display(\"%0d %0d\", got, g.q.size());\n"
       "  end\n"
       "endmodule\n",
       "7 1\n"},
      {"package pk;\n"
       "  class K #(type T = int);\n"
       "    class N;\n"
       "      T v;\n"
       "    endclass\n"
       "  endclass\n"
       "endpackage\n"
       "typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class H #(type T = int);\n"
       "  class N;\n"
       "    T v;\n"
       "  endclass\n"
       "endclass\n"
       "class C #(type T = int, type U = int);\n"
       "  H #(T)::N a = new;\n"
       "  H #(.T(U))::N b = new;\n"
       "  pk::K #(.T(T))::N d = new;\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial begin\n"
       "    c.a.v = '1;\n"
       "    c.b.v = '1;\n"
       "    c.d.v = '1;\n"
       "    $display(\"%0d %0d %0d\", c.a.v, c.b.v, c.d.v);\n"
       "  end\n"
       "endmodule\n",
       "63 7 63\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, MethodsHaveTheArgumentsType) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  static function int formal(T x);\n"
       "    return x;\n"
       "  endfunction\n"
       "  static function int local_one();\n"
       "    T y;\n"
       "    y = 15;\n"
       "    return y;\n"
       "  endfunction\n"
       "  static function T result();\n"
       "    return 15;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial $display(\"%0d %0d %0d\", G#(T)::formal(15), "
       "G#(T)::local_one(), G#(T)::result());\n"
       "endmodule\n",
       "7 7 7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  function int formal(T x);\n"
       "    return x;\n"
       "  endfunction\n"
       "  function int local_one();\n"
       "    U y;\n"
       "    y = 255;\n"
       "    return y;\n"
       "  endfunction\n"
       "  function T result();\n"
       "    return 255;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial $display(\"%0d %0d %0d\", c.formal(255), c.local_one(), "
       "c.result());\n"
       "endmodule\n",
       "63 7 63\n"},
      {"typedef string T;\n"
       "typedef int U;\n"
       "class C #(type T = int, type U = int);\n"
       "  function U mark(T n);\n"
       "    U s;\n"
       "    s = $sformatf(\"%0d!\", n);\n"
       "    return s;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial $display(\"%s\", c.mark(5));\n"
       "endmodule\n",
       "5!\n"},
      {"typedef struct { int a; int b; } T;\n"
       "typedef struct { int b; int a; } U;\n"
       "class C #(type T = int, type U = int);\n"
       "  function int a_of(T s);\n"
       "    return s.a;\n"
       "  endfunction\n"
       "  function U turned(T s);\n"
       "    U r;\n"
       "    r.a = s.b;\n"
       "    r.b = s.a;\n"
       "    return r;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  U given;\n"
       "  T got;\n"
       "  initial begin\n"
       "    given.b = 1;\n"
       "    given.a = 2;\n"
       "    got = c.turned(given);\n"
       "    $display(\"%0d %0d\", c.a_of(given), got.a);\n"
       "  end\n"
       "endmodule\n",
       "2 1\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  function int t_steps();\n"
       "    int n = 0;\n"
       "    for (T i = 1; i != 0; i++) n++;\n"
       "    return n;\n"
       "  endfunction\n"
       "  function int u_steps();\n"
       "    int n = 0;\n"
       "    for (U i = 1; i != 0; i++) n++;\n"
       "    return n;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial $display(\"%0d %0d\", c.t_steps(), c.u_steps());\n"
       "endmodule\n",
       "63 7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class B #(type T = int);\n"
       "  virtual function int f(T y);\n"
       "    return y;\n"
       "  endfunction\n"
       "endclass\n"
       "class D #(type T = int) extends B #(T);\n"
       "  virtual function int f(T y);\n"
       "    return y + 1;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  D #(T) d = new;\n"
       "  B #(T) b;\n"
       "  initial begin\n"
       "    b = d;\n"
       "    $display(\"%0d\", b.f(255));\n"
       "  end\n"
       "endmodule\n",
       "8\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int);\n"
       "  extern function T cut(T y);\n"
       "endclass\n"
       "function C::T C::cut(T y);\n"
       "  return y;\n"
       "endfunction\n"
       "module top;\n"
       "  C #(T) c = new;\n"
       "  initial $display(\"%0d\", c.cut(255));\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [2:0] T;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "class H #(type T = int);\n"
       "  static function void show();\n"
       "    C #(T, int) c;\n"
       "    c = new;\n"
       "    c.a = '1;\n"
       "    c.b = '1;\n"
       "    $display(\"%0d %0d\", c.a, c.b);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial H#(T)::show();\n"
       "endmodule\n",
       "7 -1\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  static function void show();\n"
       "    struct {\n"
       "      struct {\n"
       "        T a;\n"
       "        U b;\n"
       "      } inner;\n"
       "      T c;\n"
       "    } s;\n"
       "    s.inner.a = '1;\n"
       "    s.inner.b = '1;\n"
       "    s.c = '1;\n"
       "    $display(\"%0d %0d %0d\", s.inner.a, s.inner.b, s.c);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial C #(U, T)::show();\n"
       "endmodule\n",
       "63 7 63\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class H #(type T = int);\n"
       "  typedef T t;\n"
       "endclass\n"
       "class C #(type T = int, type U = int);\n"
       "  static function void show();\n"
       "    H #(T)::t a;\n"
       "    H #(.T(U))::t b;\n"
       "    a = '1;\n"
       "    b = '1;\n"
       "    $display(\"%0d %0d\", a, b);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial C #(U, T)::show();\n"
       "endmodule\n",
       "63 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, ExpressionsReadTheArgumentsType) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a = '1;\n"
       "  U b = '0;\n"
       "  logic [8:0] r;\n"
       "  function void pack();\n"
       "    r = {>>{a, b}};\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial begin\n"
       "    c.pack();\n"
       "    $display(\"%0d\", c.r);\n"
       "  end\n"
       "endmodule\n",
       "504\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  function int t_is_wide();\n"
       "    return type(T) == type(logic [5:0]);\n"
       "  endfunction\n"
       "  function int u_is_wide();\n"
       "    return type(U) == type(logic [5:0]);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial $display(\"%0d %0d\", c.t_is_wide(), c.u_is_wide());\n"
       "endmodule\n",
       "1 0\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  rand T a;\n"
       "  rand U b;\n"
       "  constraint full { a == 63; b == 7; }\n"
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
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int, int W = $bits(T));\n"
       "  localparam int L = $bits(T);\n"
       "  static function int size();\n"
       "    return $bits(T);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial $display(\"%0d %0d %0d\", G#(T)::W, G#(T)::L, "
       "G#(T)::size());\n"
       "endmodule\n",
       "3 3 3\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  typedef T t;\n"
       "  localparam type L = T;\n"
       "  t a;\n"
       "  L b;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial begin\n"
       "    g.a = '1;\n"
       "    g.b = '1;\n"
       "    $display(\"%0d %0d\", g.a, g.b);\n"
       "  end\n"
       "endmodule\n",
       "7 7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class G #(type T = int);\n"
       "  static function int w();\n"
       "    T v;\n"
       "    return $bits(v);\n"
       "  endfunction\n"
       "endclass\n"
       "class C #(type T = int, type U = int);\n"
       "  rand int a;\n"
       "  rand int b[2];\n"
       "  rand int d;\n"
       "  constraint k {\n"
       "    a dist { G#(T)::w() := 1 };\n"
       "    foreach (b[i]) b[i] == G#(U)::w() + i;\n"
       "    soft d == G#(.T(T))::w();\n"
       "  }\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  int done;\n"
       "  initial begin\n"
       "    done = c.randomize();\n"
       "    $display(\"%0d %0d %0d %0d %0d\", done, c.a, c.b[0], c.b[1], "
       "c.d);\n"
       "  end\n"
       "endmodule\n",
       "1 6 3 4 6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, APrefixReadsTheArgumentsType) {
  const Design kDesigns[] = {
      {"class T;\n"
       "  typedef byte t;\n"
       "endclass\n"
       "class C #(type T = int);\n"
       "  typedef T::t m;\n"
       "  m v;\n"
       "endclass\n"
       "module top;\n"
       "  C #(T) c = new;\n"
       "  initial $display(\"%0d\", $bits(c.v));\n"
       "endmodule\n",
       "8\n"},
      {"class T;\n"
       "  static function int id();\n"
       "    return 1;\n"
       "  endfunction\n"
       "endclass\n"
       "class U;\n"
       "  static function int id();\n"
       "    return 2;\n"
       "  endfunction\n"
       "endclass\n"
       "class C #(type T = int, type U = int);\n"
       "  function int t_id();\n"
       "    return T::id();\n"
       "  endfunction\n"
       "  function int u_id();\n"
       "    return U::id();\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(U, T) c = new;\n"
       "  initial $display(\"%0d %0d\", c.t_id(), c.u_id());\n"
       "endmodule\n",
       "2 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, ADerivedClassGivesItsBaseTheArgument) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "class D #(type T = int) extends G #(T);\n"
       "endclass\n"
       "module top;\n"
       "  D #(T) d = new;\n"
       "  initial begin\n"
       "    d.v = '1;\n"
       "    $display(\"%0d\", d.v);\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [2:0] T;\n"
       "class G #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "class D extends G #(T);\n"
       "endclass\n"
       "module top;\n"
       "  D d = new;\n"
       "  initial begin\n"
       "    d.v = '1;\n"
       "    $display(\"%0d\", d.v);\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "class D #(type T = int, type U = int) extends C #(U, T);\n"
       "endclass\n"
       "module top;\n"
       "  D #(T, U) c = new;\n"
       "  initial begin\n"
       "    c.a = '1;\n"
       "    c.b = '1;\n"
       "    $display(\"%0d %0d\", c.a, c.b);\n"
       "  end\n"
       "endmodule\n",
       "63 7\n"},
      {"class T;\n"
       "  int x = 5;\n"
       "endclass\n"
       "class G #(type T) extends T;\n"
       "endclass\n"
       "module top;\n"
       "  G #(T) g = new;\n"
       "  initial $display(\"%0d\", g.x);\n"
       "endmodule\n",
       "5\n"},
      {"typedef logic [2:0] T;\n"
       "interface class I #(type T = int);\n"
       "  pure virtual function T f();\n"
       "endclass\n"
       "class K implements I #(T);\n"
       "  virtual function T f();\n"
       "    return 15;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  K k = new;\n"
       "  I #(T) i;\n"
       "  initial begin\n"
       "    i = k;\n"
       "    $display(\"%0d\", i.f());\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "interface class I #(type T = int);\n"
       "  pure virtual function T full();\n"
       "endclass\n"
       "interface class J #(type T = int) extends I #(T);\n"
       "endclass\n"
       "class C #(type T = int) implements J #(T);\n"
       "  virtual function T full();\n"
       "    return '1;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  C #(T) c = new;\n"
       "  I #(T) i;\n"
       "  initial begin\n"
       "    i = c;\n"
       "    $display(\"%0d\", i.full());\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(OwnTypeParameterSim, AClassHandsItsParameterOn) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] T;\n"
       "class B #(type T = int);\n"
       "  T v;\n"
       "endclass\n"
       "class G #(type T);\n"
       "  T v;\n"
       "  function new();\n"
       "    v = new;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  G #(B #(T)) g = new;\n"
       "  initial begin\n"
       "    g.v.v = '1;\n"
       "    $display(\"%0d\", g.v.v);\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "class H #(type T = int);\n"
       "  C #(T, int) c = new;\n"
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
      {"typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a;\n"
       "  U b;\n"
       "endclass\n"
       "class H #(type V = U);\n"
       "  C #(V, int) c = new;\n"
       "endclass\n"
       "module top;\n"
       "  H h = new;\n"
       "  initial begin\n"
       "    h.c.a = '1;\n"
       "    h.c.b = '1;\n"
       "    $display(\"%0d %0d\", h.c.a, h.c.b);\n"
       "  end\n"
       "endmodule\n",
       "63 -1\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class C #(type T = int, type U = int);\n"
       "  T a = '1;\n"
       "  U b = '1;\n"
       "endclass\n"
       "class D #(type T = int, type U = int);\n"
       "  C #(U, T) c = new;\n"
       "endclass\n"
       "module top;\n"
       "  D #(U, T) d = new;\n"
       "  initial $display(\"%0d %0d\", d.c.a, d.c.b);\n"
       "endmodule\n",
       "7 63\n"},
      {"typedef logic [2:0] T;\n"
       "class O #(type T = int);\n"
       "  class I;\n"
       "    T v;\n"
       "  endclass\n"
       "  I i;\n"
       "  function new();\n"
       "    i = new;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  O #(T) o = new;\n"
       "  initial begin\n"
       "    o.i.v = '1;\n"
       "    $display(\"%0d\", o.i.v);\n"
       "  end\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [2:0] T;\n"
       "typedef logic [5:0] U;\n"
       "class O #(type T = int);\n"
       "  class N #(type T = int);\n"
       "    T v = '1;\n"
       "  endclass\n"
       "  N #(T) n = new;\n"
       "endclass\n"
       "module top;\n"
       "  O #(T) o = new;\n"
       "  initial $display(\"%0d\", o.n.v);\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ClassConstantSizesRun, APropertyIsSizedByTheLabelsOfItsClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(class P;
  typedef enum {A = 2, B} e_t;
  enum {C = 3, D} e;
  localparam int M = B + 1;
  int q [B];
  bit [B:0] v;
  int r [D];
  int s [M];
endclass
class S #(int N = 2);
  typedef enum {A = N, B} e_t;
  enum {C = N + 1, D} e;
  localparam int M = B + 1;
  int q [B];
  bit [B:0] v;
  int r [D];
  int s [M];
endclass
module m;
  P p = new;
  S #() d = new;
  S #(5) w = new;
  initial begin
    p.q[2] = 9;
    d.q[2] = 9;
    w.q[5] = 9;
    $display("%0d %0d %0d %0d %0d", $size(p.q), $bits(p.v), $size(p.r),
             $size(p.s), p.q[2]);
    $display("%0d %0d %0d %0d %0d", $size(d.q), $bits(d.v), $size(d.r),
             $size(d.s), d.q[2]);
    $display("%0d %0d %0d %0d %0d", $size(w.q), $bits(w.v), $size(w.r),
             $size(w.s), w.q[5]);
  end
endmodule
)",
                       f),
            "3 4 4 4 9\n3 4 4 4 9\n6 7 7 7 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassConstantSizesRun, APropertyIsSizedByTheConstantsOfItsBaseClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(class B0 #(int N = 2);
  typedef enum {A = N, B} e_t;
  localparam int M = N + 2;
endclass
class D0 extends B0;
  int q [M];
  int r [B];
  bit [M:0] v;
endclass
class D1 extends B0 #(4);
  int q [M];
  int r [B];
  bit [M:0] v;
endclass
class D2 #(int K = 1) extends B0 #(K);
  int q [M];
  int r [B];
  bit [M:0] v;
endclass
module m;
  D0 a = new;
  D1 b = new;
  D2 #(5) c = new;
  D2 #(7) d = new;
  initial begin
    $display("%0d %0d %0d", $size(a.q), $size(a.r), $bits(a.v));
    $display("%0d %0d %0d", $size(b.q), $size(b.r), $bits(b.v));
    $display("%0d %0d %0d", $size(c.q), $size(c.r), $bits(c.v));
    $display("%0d %0d %0d", $size(d.q), $size(d.r), $bits(d.v));
  end
endmodule
)",
                       f),
            "4 3 5\n6 5 7\n7 6 8\n9 8 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassConstantSizesRun, ANestedClasssPropertyIsSizedByTheLabelsAroundIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(class O #(int N = 2);
  typedef enum {A = N, B} e_t;
  localparam int M = N + 2;
  class I;
    int q [B];
    int r [M];
    bit [B:0] v;
  endclass
  I i = new;
endclass
module m;
  O #() o = new;
  O #(5) w = new;
  initial begin
    $display("%0d %0d %0d", $size(o.i.q), $size(o.i.r), $bits(o.i.v));
    $display("%0d %0d %0d", $size(w.i.q), $size(w.i.r), $bits(w.i.v));
  end
endmodule
)",
                       f),
            "3 4 4\n6 7 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassConstantSizesRun, AMembersOwnTypeTakesTheLabelsOfItsClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(class S #(int N = 2);
  typedef enum {A = N, B} e_t;
  localparam bit [B:0] P = '1;
  typedef struct packed {
    bit [B:0] f;
  } s_t;
  s_t p;
endclass
module m;
  S #() d = new;
  S #(5) w = new;
  initial $display("%0d %0d %0d %0d", S #()::P, S #(5)::P, $bits(d.p),
                   $bits(w.p));
endmodule
)",
                       f),
            "15 127 4 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassConstantSizesRun, AParametersDefaultTakesTheLabelsOfItsList) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          R"(class C #(int N = 2, parameter enum {A = N, B} e = A, int M = B);
  typedef int t [M];
  int q [M];
  function int held();
    return M;
  endfunction
endclass
module m;
  C #()::t x;
  C #(5)::t y;
  C #() c = new;
  C #(5) d = new;
  initial begin
    $display("%0d %0d %0d", $size(x), $size(c.q), c.held());
    $display("%0d %0d %0d", $size(y), $size(d.q), d.held());
  end
endmodule
)",
          f),
      "3 3 3\n6 6 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassConstantSizesRun,
     AStaticPropertyIsSizedByTheConstantsOfItsBaseClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(class B0 #(int N = 2);
  typedef enum {A = N, B} e_t;
  localparam int M = N + 2;
endclass
class D extends B0 #(4);
  static int q [M];
  static int r [B];
  static bit [M:0] v;
endclass
module m;
  initial begin
    D::q[5] = 9;
    $display("%0d %0d %0d %0d", $size(D::q), $size(D::r), D::q[5],
             $bits(D::v));
  end
endmodule
)",
                       f),
            "6 5 9 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
