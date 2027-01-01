#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(TypeDeclaredAgainSim, ABlockReadsTheOuterTypeAboveItsOwn) {
  ExpectOutput(R"(package pk;
  typedef logic [2:0] T;
endpackage
module t;
  typedef logic [2:0] M;
  if (1) begin : a
    logic [7:0] v [2];
    initial begin
      v = '{M: 9, default: 1};
      #1 $display("a %0d %h %0d", $bits(M), M'(16'hffff), v[0]);
    end
    typedef logic [7:0] M;
  end
  if (1) begin : b
    import pk::T;
    if (1) begin : c
      logic [7:0] v [2];
      initial begin
        v = '{T: 9, default: 1};
        #2 $display("b.c %0d %h %0d", $bits(T), T'(16'hffff), v[0]);
      end
      typedef logic [7:0] T;
    end
  end
  if (1) begin : d
    typedef logic [2:0] N;
    if (1) begin : e
      logic [7:0] v [2];
      initial begin
        v = '{N: 9, default: 1};
        #3 $display("d.e %0d %h %0d", $bits(N), N'(16'hffff), v[0]);
      end
      typedef logic [7:0] N;
    end
  end
endmodule
module s;
  import pk::T;
  if (1) begin : c
    logic [7:0] v [2];
    initial begin
      v = '{T: 9, default: 1};
      #4 $display("s.c %0d %h %0d", $bits(T), T'(16'hffff), v[0]);
    end
    typedef logic [7:0] T;
  end
endmodule
module w;
  t i();
  s j();
endmodule
)",
               "a 3 7 1\nb.c 3 7 1\nd.e 3 7 1\ns.c 3 7 1\n");
  ExpectOutput(R"(typedef struct packed { logic [3:0] a, b; } S;
typedef int A [2];
module t;
  S s = 8'hab;
  A a = '{3, 4};
  initial #1 $display("module %h %h %0d %0d", s.a, s.b, $size(a), a.sum());
  typedef struct packed { logic [7:0] c, a; } S;
  typedef byte A [3];
  S u = 16'habcd;
  initial #2 $display("module %h %h", u.a, u.c);
endmodule
)",
               "module a b 2 7\nmodule cd ab\n");
  ExpectOutput(R"(typedef byte UT;
package pk;
  typedef byte PT;
endpackage
module head #(parameter type HT = byte);
  if (1) begin : g
    HT v = 300;
    typedef int HT;
    HT w = 300;
    initial #10 $display("header %0d %0d %0d %0d", $bits(v), $bits(w), v, w);
  end
endmodule
interface ifc;
  typedef byte T;
  if (1) begin : g
    T v = 300;
    typedef int T;
    T w = 300;
    initial #11 $display("interface %0d %0d %0d %0d", $bits(v), $bits(w), v, w);
  end
endinterface
program prg;
  typedef byte T;
  if (1) begin : g
    T v = 300;
    typedef int T;
    T w = 300;
    initial begin
      #12 $display("program %0d %0d %0d %0d", $bits(v), $bits(w), v, w);
      $finish(0);
    end
  end
endprogram
module top;
  import pk::PT;
  typedef byte T;
  typedef logic [7:0] V;
  typedef struct packed { logic [3:0] a, b; } S;
  typedef int A [2];
  if (1) begin : g
    T v = 300;
    wire V n = 100;
    S s = 8'hab;
    A a = '{3, 4};
    localparam int K = $bits(T);
    localparam T C = 300;
    typedef int T;
    typedef logic [15:0] V;
    typedef struct packed { logic [7:0] c, a; } S;
    typedef byte A [3];
    T w = 300;
    wire V m = 400;
    S t = 16'habcd;
    A b = '{5, 6, 7};
    localparam int L = $bits(T);
    localparam T D = 300;
    initial begin
      #1 $display("var %0d %0d %0d %0d", $bits(v), $bits(w), v, w);
      $display("net %0d %0d %0d %0d", $bits(n), $bits(m), n, m);
      $display("struct %h %h %h %h", s.a, s.b, t.a, t.c);
      $display("whole %h %h", s, t);
      $display("array %0d %0d %0d %0d", $size(a), $size(b), a[1], b[2]);
      $display("const %0d %0d %0d %0d", K, L, C, D);
    end
  end
  if (1) begin : p
    T v = 300;
    localparam type T = int;
    T w = 300;
    localparam int K = $bits(T);
    initial #2 $display("localparam %0d %0d %0d %0d %0d", $bits(v), $bits(w), v,
        w, K);
  end
  T after = 300;
  if (1) begin : u
    UT v = 300;
    typedef int UT;
    UT w = 300;
    initial #3 $display("unit %0d %0d %0d %0d", $bits(v), $bits(w), v, w);
  end
  if (1) begin : i
    PT v = 300;
    typedef int PT;
    PT w = 300;
    initial #4 $display("import %0d %0d %0d %0d", $bits(v), $bits(w), v, w);
  end
  if (1) begin : o
    typedef byte Q;
    if (1) begin : n
      Q v = 300;
      typedef int Q;
      Q w = 300;
      initial #5 $display("block %0d %0d %0d %0d", $bits(v), $bits(w), v, w);
    end
    Q x = 300;
    initial #6 $display("outer %0d %0d", $bits(x), x);
  end
  case (1)
    1: begin : c
      T v = 300;
      typedef int T;
      T w = 300;
      initial #7 $display("case %0d %0d %0d %0d", $bits(v), $bits(w), v, w);
    end
  endcase
  for (genvar z = 0; z < 2; z++) begin : l
    T v = 300;
    typedef int T;
    T w = 300;
    initial #8 $display("loop %0d %0d %0d %0d", $bits(v), $bits(w), v, w);
  end
  initial #9 $display("after %0d %0d", $bits(after), after);
  head h();
  ifc f();
  prg r();
endmodule
)",
               "var 8 32 44 300\nnet 8 16 100 400\nstruct a b cd ab\n"
               "whole ab abcd\narray 2 3 4 7\nconst 8 32 44 300\n"
               "localparam 8 32 44 300 32\nunit 8 32 44 300\n"
               "import 8 32 44 300\nblock 8 32 44 300\nouter 8 44\n"
               "case 8 32 44 300\nloop 8 32 44 300\nloop 8 32 44 300\n"
               "after 8 44\nheader 8 32 44 300\ninterface 8 32 44 300\n"
               "program 8 32 44 300\n");
  ExpectOutput(R"(typedef struct packed { logic [3:0] a, b; } S;
module t;
  S s = 8'hab;
  if (1) begin : early
    S n = 8'h12;
    initial #1 $display("nested %h %h", n.a, n.b);
  end
  typedef struct packed { logic [7:0] c, a; } S;
  S u = 16'habcd;
  initial #4 $display("module %h %h %h %h", s.a, s.b, u.a, u.c);
  if (1) begin : g
    typedef struct packed { logic [3:0] e, a; } S;
    S w = 8'hef;
    if (1) begin : h
      S x = 8'hcd;
      typedef struct packed { logic [1:0] f, a; } S;
      S y = 4'b1001;
      initial #5 $display("block %h %h %h %h", x.a, x.e, y.a, y.f);
    end
    initial #6 $display("around %h %h", w.a, w.e);
  end
endmodule
)",
               "nested 1 2\nmodule a b cd ab\nblock d c 1 2\naround f e\n");
}

TEST(TypeDeclaredAgainSim, AFunctionOfABlockReadsTheTypeAboveIt) {
  ExpectOutput(R"(package pk;
  int x = 70;
  typedef logic [2:0] T;
endpackage
module w;
  int x = 1;
  typedef logic [4:0] M;
  if (1) begin : g
    int v = 5;
    function automatic int above();
      return v * 1000 + x;
    endfunction
    function automatic int above_t();
      M l;
      l = 16'hffff;
      return l;
    endfunction
    initial #1 $display("a %0d %0d %0d", above(), above_t(), below());
    import pk::x;
    typedef logic [1:0] M;
    function automatic int below();
      M l;
      l = 16'hffff;
      return x * 1000 + l;
    endfunction
    initial #2 $display("b %0d %0d %0d", above(), above_t(), below());
  end
endmodule
)",
               "a 5001 31 70003\nb 5001 31 70003\n");
}

TEST(TypeDeclaredAgainSim, AnotherNameKeepsTheTypeItWasGiven) {
  ExpectOutput(R"(module t;
  typedef logic [2:0] T;
  typedef struct packed { logic [3:0] a, b; } S;
  if (1) begin : g
    typedef T U;
    typedef T [1:0] P;
    typedef T R [3];
    typedef struct packed { T x; logic y; } M;
    typedef S SS;
    U u0;
    typedef logic T;
    typedef struct packed { logic [7:0] c, a; } S;
    U u; P p; R r; M m; T t; SS s;
    localparam U C = 7;
    initial begin
      #1 $display("u0=%0d u=%0d p=%0d r=%0d m=%0d t=%0d s=%0d", $bits(u0),
                  $bits(u), $bits(p), $bits(r), $bits(m), $bits(t), $bits(s));
      $display("U=%0d P=%0d M=%0d SS=%0d", $bits(U), $bits(P), $bits(M),
          $bits(SS));
      s = 8'hab;
      $display("%h %h", s.a, s.b);
      $display("C=%0d", C);
    end
  end
endmodule
)",
               "u0=3 u=3 p=6 r=9 m=4 t=1 s=8\nU=3 P=6 M=4 SS=8\na b\nC=7\n");
  ExpectOutput(R"(typedef logic [2:0] T;
class C;
  typedef T U;
  typedef logic T;
  U cu; T ct;
endclass
interface ifc;
  typedef T U;
  typedef logic T;
  U iu; T it;
  initial #1 $display("interface %0d %0d", $bits(iu), $bits(it));
endinterface
program prg;
  typedef T U;
  typedef logic T;
  U u; T t;
  initial begin
    u = 7;
    #4 $display("program %0d %0d %0d", $bits(u), $bits(t), u);
    $finish(0);
  end
endprogram
module t;
  ifc i();
  prg p();
  C c = new;
  initial begin
    c.cu = 7;
    c.ct = 3;
    #2 $display("class %0d %0d %0d %0d", $bits(c.cu), $bits(c.ct), c.cu, c.ct);
  end
endmodule
)",
               "interface 3 1\nclass 3 1 7 1\nprogram 3 1 7\n");
  ExpectOutput(R"(typedef logic [2:0] T;
module al2;
  typedef T U;
  typedef struct packed { T x; logic y; } M;
  typedef logic T;
  U u; M m; T t;
  initial $display("u=%0d m=%0d t=%0d U=%0d", $bits(u), $bits(m), $bits(t),
      $bits(U));
endmodule
)",
               "u=3 m=4 t=1 U=3\n");
  ExpectOutput(R"(module al3;
  typedef logic [2:0] T;
  initial begin
    typedef T U;
    typedef logic T;
    U u; T t;
    u = 7; t = 3;
    $display("u=%0d t=%0d %0d %0d", $bits(u), $bits(t), u, t);
  end
  function automatic int f();
    typedef T U;
    typedef logic T;
    U u; T t;
    u = 7; t = 3;
    return u * 10 + t;
  endfunction
  initial #1 $display("%0d", f());
endmodule
)",
               "u=3 t=1 7 1\n71\n");
  ExpectOutput(R"(package p; typedef logic [2:0] T; endpackage
module al4;
  import p::*;
  if (1) begin : g
    typedef T U;
    typedef logic T;
    U u; T t;
    initial $display("u=%0d t=%0d", $bits(u), $bits(t));
  end
  if (1) begin : h
    typedef T U;
    localparam type T = logic;
    U u; T t;
    initial #1 $display("u=%0d t=%0d", $bits(u), $bits(t));
  end
  if (1) begin : i
    localparam type U = T;
    typedef logic T;
    U u; T t;
    initial #2 $display("u=%0d t=%0d", $bits(u), $bits(t));
  end
endmodule
)",
               "u=3 t=1\nu=3 t=1\nu=3 t=1\n");
  ExpectOutput(R"(module sub #(parameter type P = int) (input P i);
  initial #2 $display("sub %0d", $bits(i));
endmodule
module al7;
  typedef logic [2:0] T;
  if (1) begin : g
    typedef T U;
    typedef logic T;
    U u; wire U n = 7; U q [$]; U d [2];
    sub #(U) s(u);
    function automatic U f(U x); return x; endfunction
    initial begin
      u = 7; q.push_back(7); d[1] = 7;
      #1 $display("n=%0d q=%0d d=%0d f=%0d c=%0d %b", n, q[0], d[1], f(7),
          U'(15), type(U) == type(logic [2:0]));
    end
  end
endmodule
)",
               "n=7 q=7 d=7 f=7 c=7 1\nsub 3\n");
  ExpectOutput(R"(module al8;
  typedef logic [2:0] T;
  for (genvar i = 0; i < 1; i++) begin : g
    typedef T U;
    if (1) begin : h
      typedef U V;
      typedef logic T;
      typedef byte U;
      V v; T t; U u;
      initial $display("v=%0d t=%0d u=%0d", $bits(v), $bits(t), $bits(u));
    end
    U u2;
    initial #1 $display("u2=%0d", $bits(u2));
  end
endmodule
)",
               "v=3 t=1 u=8\nu2=3\n");
}

TEST(TypeDeclaredAgainSim, AnotherNameKeepsAnEnumerationAndAStructure) {
  ExpectOutput(R"(typedef enum logic [2:0] {E0, E1, E2} T;
typedef struct packed { logic [3:0] a, b; } S;
module al10;
  typedef T U;
  typedef S SS;
  typedef int T;
  typedef struct packed { logic [7:0] c, a; } S;
  U e; SS s;
  initial begin
    e = E2; s = 8'hab;
    #1 $display("%s %0d %h %0d", e.name(), $bits(e), s.a, $bits(s));
  end
endmodule
)",
               "E2 3 a 8\n");
}

}  // namespace
