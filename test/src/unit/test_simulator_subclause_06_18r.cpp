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

TEST(TypeDeclaredAgainSim, ATypedefsSizeFollowsItsInstanceAndItsBlock) {
  ExpectOutput(R"(module c1 #(parameter W = 8);
  typedef logic [W-1:0] word_t;
  localparam int L = 8;
  typedef logic [L-1:0] lword_t;
  logic [15:0] x = 16'h1234;
  logic [15:0] y;
  function automatic int width(word_t a);
    word_t l;
    l = 16'hffff;
    return $bits(l) * 1000 + l;
  endfunction
  function automatic word_t ret();
    return 16'hffff;
  endfunction
  initial begin
    y = word_t'(x);
    #W $display("W=%0d cast %h stored %h wide %h l %h fn %0d ret %h bits %0d",
                W, word_t'(x), y, word_t'(x) + 16'h0100, lword_t'(x), width(1),
                ret(), $bits(word_t));
  end
endmodule
module a;
  typedef logic [3:0] t;
  initial #20 $display("a %h", t'(16'h1235));
endmodule
module b;
  typedef logic [11:0] t;
  initial #21 $display("b %h", t'(16'h1235));
endmodule
module g;
  for (genvar i = 4; i <= 8; i += 4) begin : k
    typedef logic [i-1:0] i_t;
    i_t v = 16'hffff;
    function automatic int width(i_t a);
      i_t l;
      l = 16'hffff;
      return $bits(l) * 1000 + l;
    endfunction
    initial #(22 + i) $display("g i=%0d bits %0d cast %h v %h fn %0d", i,
                               $bits(i_t), i_t'(16'h1234), v, width(1));
  end
endmodule
module t;
  c1 #(4) narrow();
  c1 wide();
  a ua();
  b ub();
  g ug();
endmodule
)",
               "W=4 cast 4 stored 0004 wide 0104 l 34 fn 4015 ret f bits 4\n"
               "W=8 cast 34 stored 0034 wide 0134 l 34 fn 8255 ret ff bits 8\n"
               "a 5\nb 235\ng i=4 bits 4 cast 4 v f fn 4015\n"
               "g i=8 bits 8 cast 34 v ff fn 8255\n");
  ExpectOutput(R"(module t;
  typedef logic [3:0] U;
  if (1) begin : k
    typedef U U;
    U v;
    initial begin v = '1; #1 $display("%0d %0d %0h", $bits(U), $bits(v), v); end
  end
endmodule
)",
               "4 4 f\n");
  ExpectOutput(R"(module m #(parameter type T = logic [7:0]);
  if (1) begin : g
    typedef T T;
    T v;
    logic [7:0] a [2];
    initial begin
      v = '1;
      a = '{T: 9, default: 1};
      #($bits(T)) $display("%0d %0d %0d %0h", $bits(T), $bits(v), a[0], v);
    end
  end
endmodule
module t;
  m wide();
  m #(logic [3:0]) narrow();
endmodule
)",
               "4 4 1 f\n8 8 9 ff\n");
}

TEST(TypeDeclaredAgainSim, ATypedefMayHideTheTypeInItsOwnSize) {
  ExpectOutput(R"(module sub #(parameter type t = int);
  if (1) begin : g
    typedef t [1:0] t;
    t i;
    initial begin i = '1; $display("%0d %0d", $bits(i), $bits(t)); end
  end
endmodule
module top; sub #(logic [4:0]) s(); endmodule
)",
               "10 10\n");
  ExpectOutput(R"(module sub #(parameter type t = int);
  if (1) begin : g
    typedef struct { t a; int b; } t;
    t i;
    initial begin i.a = '1; i.b = 7; $display("%0d %0d %0d", $bits(i), i.a,
        i.b); end
  end
endmodule
module top; sub #(logic [4:0]) s(); endmodule
)",
               "37 31 7\n");
}

TEST(TypeDeclaredAgainSim,
     DISABLED_BitsAndTypenameDescribeTheTypeOfTheirScope) {
  ExpectOutput(R"(package pk;
  typedef logic [2:0] T;
endpackage
module t;
  typedef logic [2:0] M;
  if (1) begin : a
    localparam logic [7:0] P [2] = '{M: 9, default: 1};
    logic [7:0] v [2], n [2];
    function automatic int above();
      M l;
      l = 16'hffff;
      return $bits(M) * 1000 + l;
    endfunction
    if (1) begin : h
      initial n = '{M: 9, default: 1};
    end
    initial begin
      v = '{M: 9, default: 1};
      #1 $display("%0d %h %0d %0d %0d %0d %0d", $bits(M), M'(16'hffff), v[0],
                  P[0], n[0], above(), below());
    end
    typedef logic [7:0] M;
    localparam logic [7:0] Q [2] = '{M: 9, default: 1};
    function automatic int below();
      M l;
      l = 16'hffff;
      return $bits(M) * 1000 + l;
    endfunction
    logic [7:0] w [2], m [2];
    if (1) begin : k
      initial m = '{M: 9, default: 1};
    end
    initial begin
      w = '{M: 9, default: 1};
      #2 $display("%0d %h %0d %0d %0d %0d %0d", $bits(M), M'(16'hffff), w[0],
                  Q[0], m[0], above(), below());
    end
  end
  for (genvar i = 7; i <= 8; i++) begin : b
    import pk::T;
    typedef logic [2:0] N;
    if (1) begin : c
      logic [7:0] v [2], w [2];
      initial begin
        v = '{T: 9, default: 1};
        w = '{N: 9, default: 1};
        #i $display("%0d %h %0d, %0d %h %0d", $bits(T), T'(16'hffff), v[0],
                    $bits(N), N'(16'hffff), w[0]);
      end
      typedef logic [i-1:0] T;
      typedef logic [i-1:0] N;
      logic [7:0] x [2], y [2];
      initial begin
        x = '{T: 9, default: 1};
        y = '{N: 9, default: 1};
        #(i + 10) $display("%0d %h %0d, %0d %h %0d", $bits(T), T'(16'hffff),
                           x[0], $bits(N), N'(16'hffff), y[0]);
      end
    end
  end
endmodule
)",
               "3 7 1 1 1 3007 8255\n8 ff 9 9 9 3007 8255\n3 7 1, 3 7 1\n"
               "3 7 1, 3 7 1\n7 7f 1, 7 7f 1\n8 ff 9, 8 ff 9\n");
  ExpectOutput(R"(module t;
  typedef logic [2:0] M;
  typedef logic [4:0] R;
  if (1) begin : a
    typedef logic [7:0] M;
    initial #1 $display("a %0d %h %0d", $bits(M), M'(16'hffff), $bits(R));
  end
  if (1) begin : b
    typedef logic [2:0] N;
    if (1) begin : c
      typedef logic [7:0] N;
      initial #2 $display("b.c %0d %h", $bits(N), N'(16'hffff));
    end
    initial #3 $display("b %0d %h", $bits(N), N'(16'hffff));
  end
  for (genvar i = 4; i <= 8; i += 4) begin : l
    typedef logic [i-1:0] M;
    M v;
    initial #i $display("l %0d %0d %h", $bits(M), $bits(v), M'(16'hffff));
  end
endmodule
)",
               "a 8 ff 5\nb.c 8 ff\nb 3 7\nl 4 4 f\nl 8 8 ff\n");
  ExpectOutput(R"(typedef logic [1:0] U;
module a;
  typedef logic [2:0] M;
  typedef int A [2];
  initial #1 $display("a %0d %0d", $bits(M), $bits(A));
endmodule
module b;
  typedef logic [6:0] M;
  typedef byte A [3];
  initial #2 $display("b %0d %0d", $bits(M), $bits(A));
endmodule
module c;
  typedef logic [2:0] M;
  typedef int A [2];
  if (1) begin : g
    typedef logic [7:0] M;
    typedef byte A [3];
    typedef shortint B [5];
    typedef logic [8:0] U;
    localparam type P = logic [9:0];
    A v;
    initial #3 $display("g %0d %0d %0d %0d %0d %0d", $bits(M), $bits(A),
        $bits(B),
                        $bits(U), $bits(P), $bits(v));
  end
  if (1) begin : h
    typedef M Q;
    typedef struct packed { logic [3:0] x; } M;
    initial #4 $display("h %0d %0d", $bits(Q), $bits(M));
  end
endmodule
module t;
  a ia();
  b ib();
  c ic();
endmodule
)",
               "a 3 64\nb 7 24\ng 8 24 80 9 10 24\nh 3 4\n");
  ExpectOutput(R"(typedef logic [8:0] T;
module a;
  typedef logic [2:0] T;
  if (1) begin : g
    typedef logic [6:0] T;
    typedef byte U [4];
    T v;
    U w;
    initial #1 $display("block %0d %0d %0d %0d", $bits(T), $size(T),
                        $bits(U), $bits(v));
  end
  initial #2 $display("module %0d %0d", $bits(T), $size(T));
endmodule
module b;
  typedef logic [4:0] T;
  initial #3 $display("other %0d %0d", $bits(T), $size(T));
endmodule
module c;
  T early = '1;
  localparam int K = $bits(T);
  function automatic int f();
    T l;
    l = '1;
    return l;
  endfunction
  initial #4 $display("early %0d %0d %0d %0d", $bits(early), K, f(), early);
  typedef logic [1:0] T;
  T late = '1;
  initial #5 $display("late %0d %0d", $bits(late), late);
endmodule
module t;
  a x();
  b y();
  c z();
endmodule
)",
               "block 7 7 32 7\nmodule 3 3\nother 5 5\nearly 9 9 511 511\n"
               "late 2 3\n");
  ExpectOutput(R"(typedef longint T;
module a;
  typedef shortint T;
  if (1) begin : g
    typedef byte T;
    initial #1 $display("block %s", $typename(T));
  end
  initial #2 $display("module %s", $typename(T));
endmodule
module b;
  typedef int T;
  initial #3 $display("other %s", $typename(T));
endmodule
module c;
  initial #4 $display("early %s", $typename(T));
  typedef integer T;
  initial #5 $display("late %s", $typename(T));
endmodule
module t;
  a x();
  b y();
  c z();
endmodule
)",
               "block byte\nmodule shortint\nother int\nearly longint\n"
               "late integer\n");
}

TEST(TypeDeclaredAgainSim, DISABLED_AModuleReadsTheUnitsTypeAboveItsOwn) {
  ExpectOutput(R"(typedef logic [7:0] T;
module t;
  localparam logic [7:0] A [2] = '{T: 9, default: 1};
  localparam int B = $bits(T);
  logic [7:0] v [2];
  logic [7:0] w [2] = '{T: 9, default: 1};
  initial begin
    v = '{T: 9, default: 1};
    #1 $display("above A %0d B %0d v %0d w %0d bits %0d cast %h", A[0], B, v[0],
        w[0], $bits(T), T'(16'hffff));
  end
  typedef logic [3:0] T;
  localparam logic [7:0] C [2] = '{T: 9, default: 1};
  initial begin
    #2 v = '{T: 9, default: 1};
    $display("below C %0d v %0d bits %0d cast %h", C[0], v[0], $bits(T),
        T'(16'hffff));
  end
endmodule
)",
               "above A 9 B 8 v 9 w 9 bits 8 cast ff\n"
               "below C 1 v 1 bits 4 cast f\n");
  ExpectOutput(R"(typedef struct packed { logic [3:0] a, b; } S;
module t;
  initial begin
    S l;
    typedef struct packed { logic [7:0] d, a; } S;
    S k;
    l = 8'h34;
    k = 16'h5678;
    #2 $display("local %h %h %h %h", l.a, l.b, k.a, k.d);
  end
  initial begin
    S l;
    l = 8'h9a;
    #3 $display("process %h %h", l.a, l.b);
  end
  function automatic int above(S f);
    return f.a * 100 + f.b;
  endfunction
  typedef struct packed { logic [7:0] c, a; } S;
  initial #4 $display("module %0d", above(8'h12));
endmodule
)",
               "local 3 4 78 56\nprocess 9 a\nmodule 102\n");
}

TEST(TypeDeclaredAgainSim, DISABLED_AnotherNameKeepsAnArraysDimensions) {
  ExpectOutput(R"(module al1;
  typedef logic [2:0] T;
  typedef struct packed { logic [3:0] a, b; } S;
  typedef int A [2];
  if (1) begin : g
    typedef T U;
    typedef T [1:0] P;
    typedef T R [3];
    typedef struct packed { T x; logic y; } M;
    typedef S SS;
    typedef A AA;
    U u0;
    typedef logic T;
    typedef struct packed { logic [7:0] c, a; } S;
    typedef byte A [5];
    U u; P p; R r; M m; T t; SS s; AA a;
    initial $display("u0=%0d u=%0d p=%0d r=%0d m=%0d t=%0d s=%0d a=%0d",
        $bits(u0), $bits(u), $bits(p), $bits(r), $bits(m), $bits(t), $bits(s),
        $bits(a));
    initial #1 $display("U=%0d P=%0d R=%0d M=%0d T=%0d SS=%0d AA=%0d", $bits(U),
        $bits(P), $bits(R), $bits(M), $bits(T), $bits(SS), $bits(AA));
    initial #2 begin s = 8'hab; $display("%h %h", s.a, s.b); end
    localparam U C = 7;
    initial #3 $display("C=%0d", C);
  end
endmodule
)",
               "u0=3 u=3 p=6 r=9 m=4 t=1 s=8 a=64\n"
               "U=3 P=6 R=9 M=4 T=1 SS=8 AA=64\na b\nC=7\n");
  ExpectOutput(R"(module al5;
  typedef logic [2:0] T;
  typedef int A [2];
  if (1) begin : g
    typedef T R [3];
    typedef A AA;
    R r; AA a;
    initial #1 $display("r=%0d a=%0d R=%0d AA=%0d", $bits(r), $bits(a),
        $bits(R), $bits(AA));
  end
endmodule
)",
               "r=9 a=64 R=9 AA=64\n");
  ExpectOutput(R"(module al9;
  typedef int A [2];
  typedef A AA;
  AA a;
  initial #1 $display("module: a=%0d A=%0d AA=%0d size=%0d", $bits(a), $bits(A),
      $bits(AA), $size(a));
  if (1) begin : g
    typedef A BB;
    BB b; A c;
    initial begin
      b[1] = 5;
      #2 $display("block, alias here: b=%0d c=%0d BB=%0d size=%0d %0d",
          $bits(b), $bits(c), $bits(BB), $size(b), b[1]);
    end
  end
  if (1) begin : h
    typedef int D [2];
    typedef D DD;
    D d; DD e;
    initial #3 $display("block, both here: d=%0d e=%0d size=%0d", $bits(d),
        $bits(e), $size(e));
  end
endmodule
)",
               "module: a=64 A=64 AA=64 size=2\n"
               "block, alias here: b=64 c=64 BB=64 size=2 5\n"
               "block, both here: d=64 e=64 size=2\n");
}

TEST(TypeDeclaredAgainSim, DISABLED_EnumerationsOfOneNameKeepTheirMembers) {
  ExpectOutput(R"(module a;
  typedef enum logic [2:0] {E0, E1, E2} T;
  T e = E2;
  initial #1 $display("a %s %0d", e.name(), e.num());
  if (1) begin : g
    typedef enum logic [5:0] {F0, F1, F2, F3} T;
    T f = F2;
    initial #2 $display("g %s %0d", f.name(), f.num());
  end
endmodule
module b;
  typedef enum logic [2:0] {H0, H1, H2, H3, H4} T;
  T h = H2;
  initial #3 $display("b %s %0d", h.name(), h.num());
endmodule
module c;
  typedef enum logic [2:0] {E0, E1, E2} T;
  if (1) begin : g
    T e = E2;
    typedef int T;
    T w = 300;
    initial #4 $display("c %s %0d %0d", e.name(), e.num(), w);
  end
endmodule
module t;
  a x();
  b y();
  c z();
endmodule
)",
               "a E2 3\ng F2 4\nb H2 5\nc E2 3 300\n");
  ExpectOutput(R"(module t;
  typedef enum logic [2:0] { E0, E1, E2 } E;
  if (1) begin : g
    E e = E2;
    typedef enum logic [5:0] { F0, F1, F2 } E;
    E f = F1;
    initial #1 $display("enum %s %s %0d %0d", e.name(), f.name(), $bits(e),
        $bits(f));
  end
endmodule
)",
               "enum E2 F1 3 6\n");
}

TEST(TypeDeclaredAgainSim, DISABLED_AConstantIsCutToTheTypeOfItsCast) {
  ExpectOutput(R"(module m #(parameter W = 8);
  typedef logic [W-1:0] w_t;
  typedef logic [7:0] f_t;
  localparam int CP = w_t'(16'h1234);
  localparam int CF = f_t'(16'h1234);
  logic [w_t'(16'h104)-1:0] v;
  initial #W $display("W=%0d CP %h CF %h v %0d", W, CP, CF, $bits(v));
endmodule
module t; m wide(); m #(4) narrow(); endmodule
)",
               "W=4 CP 00000004 CF 00000034 v 4\n"
               "W=8 CP 00000034 CF 00000034 v 4\n");
}

TEST(TypeDeclaredAgainSim, DISABLED_AQueryMeasuresAPackagesType) {
  ExpectOutput(R"(package pk;
  typedef logic [7:0] VT;
  typedef byte PT;
endpackage
module t;
  import pk::*;
  localparam int K = $size(VT);
  VT v;
  initial begin
    #1 $display("module %0d %0d %0d %0d %0d", $size(VT), $left(VT), $bits(VT),
                $size(v), K);
    $display("scoped %0d %0d", $size(pk::VT), $size(pk::PT));
  end
endmodule
module u;
  import pk::VT;
  initial #2 $display("named %0d %0d", $size(VT), $dimensions(VT));
endmodule
)",
               "module 8 7 8 8 8\nscoped 8 8\nnamed 8 1\n");
}

TEST(TypeDeclaredAgainSim,
     DISABLED_AnEnumerationUnderAnotherNameHasItsMethodsInABlock) {
  ExpectOutput(R"(module al6;
  typedef enum logic [2:0] {E0, E1, E2} T;
  typedef struct packed { logic [3:0] a, b; } S;
  if (1) begin : g
    typedef T U;
    typedef S SS;
    typedef int T;
    typedef struct packed { logic [7:0] c, a; } S;
    U e; SS s;
    initial begin
      e = E2; s = 8'hab;
      #1 $display("%s %0d %h %0d", e.name(), $bits(e), s.a, $bits(s));
    end
  end
endmodule
)",
               "E2 3 a 8\n");
}

}  // namespace
