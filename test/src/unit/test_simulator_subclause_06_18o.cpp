#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(TypedefNamedLikeAClassSim, AUseAboveAnInnerTypedefReadsTheOuterOne) {
  ExpectOutput(R"(typedef logic [7:0] T;
class Outer;
  class T;
  endclass
endclass
module top;
  initial begin
    automatic T a = 300;
    typedef int T;
    automatic T b = 300;
    $display("%0d %0d", a, b);
  end
  function automatic void f();
    T a;
    typedef int T;
    T b;
    a = 300;
    b = 300;
    $display("%0d %0d %0d %0d", a, b, $bits(a), $bits(b));
  endfunction
  initial #1 f();
  if (1) begin : g
    typedef shortint T;
    T v = 300;
    initial #2 $display("%0d %0d", v, $bits(v));
  end
  if (1) begin : h
    typedef int T;
    T v = 70000;
    initial #3 $display("%0d %0d", v, $bits(v));
  end
endmodule
)",
               "44 300\n44 300 8 32\n300 16\n70000 32\n");
}

TEST(TypedefNamedLikeAClassSim, AForwardTypedefNamesTheTypeOfItsScope) {
  ExpectOutput(R"(class Outer;
  class T;
  endclass
endclass
module top;
  typedef struct T;
  typedef T U;
  typedef struct { int i; byte j; } T;
  T a;
  U b;
  initial begin
    a = '{3, 4};
    b = a;
    $display("%0d %0d %0d", b.i, b.j, $bits(b));
  end
endmodule
)",
               "3 4 40\n");
}

TEST(TypedefNamedLikeAClassSim, AnInterfaceBasedTypedefNamesTheInterfacesType) {
  ExpectOutput(R"(class Outer;
  class T;
  endclass
endclass
interface intf;
  typedef logic [7:0] T;
endinterface
module sub(intf p);
  typedef p.T U;
  U a;
  initial begin
    a = 300;
    $display("%0d %0d", a, $bits(a));
  end
endmodule
module top;
  intf i ();
  sub s (i);
endmodule
)",
               "44 8\n");
}

TEST(TypedefNamedLikeAClassSim, ATypesOwnSizeReadsTheOuterType) {
  ExpectOutput(R"(class Far;
  class R;
  endclass
  class M;
  endclass
  class E;
  endclass
endclass
typedef logic [4:0] R;
typedef logic [4:0] M;
typedef logic [4:0] E;
module top;
  typedef logic [$bits(R):0] R;
  typedef struct packed { logic [$bits(M)+1:0] a; } M;
  typedef enum int { E0 = $bits(E), E1 } E;
  R r;
  M m;
  E e = E1;
  initial $display("%0d %0d %0d %0d", $bits(r), $bits(m), E0, e);
  if (1) begin : g
    typedef logic [$bits(R):0] R;
    typedef struct packed { logic [$bits(M)+1:0] a; } M;
    typedef enum int { G0 = $bits(E), G1 } E;
    R r;
    M m;
    E e = G1;
    initial #1 $display("%0d %0d %0d %0d", $bits(r), $bits(m), G0, e);
  end
endmodule
)",
               "6 7 5 6\n7 9 32 33\n");
}

TEST(TypedefNamedLikeAClassSim, ATypesOwnDefinitionReadsTheOuterType) {
  ExpectOutput(R"(class V #(int N = 1);
  logic [N-1:0] w;
endclass
class W #(type U = int);
  U w;
endclass
class Far;
  class A;
  endclass
  class B;
  endclass
  class C;
  endclass
  class E;
  endclass
endclass
typedef logic [4:0] A;
typedef logic [4:0] B;
typedef logic [4:0] C;
typedef logic [4:0] E;
class Holder;
  typedef V #($bits(A)) A;
  typedef W #(B) B;
  typedef type(C) C;
  typedef enum E { E0 = 3, E1 } E;
  A a;
  B b;
  C c;
  E e;
  function void run();
    a = new;
    b = new;
    $display("%0d %0d %0d %0d %0d", $bits(a.w), $bits(b.w), $bits(c), $bits(e), E1);
  endfunction
endclass
module generated;
  if (1) begin : g
    typedef V #($bits(A)) A;
    typedef W #(B) B;
    typedef type(C) C;
    typedef enum E { E0 = 3, E1 } E;
    A a;
    B b;
    C c;
    E e;
    initial begin
      #1;
      a = new;
      b = new;
      $display("%0d %0d %0d %0d %0d", $bits(a.w), $bits(b.w), $bits(c), $bits(e), E1);
    end
  end
endmodule
module procedural;
  function automatic void run();
    typedef V #($bits(A)) A;
    typedef W #(B) B;
    typedef type(C) C;
    typedef enum E { E0 = 3, E1 } E;
    A a;
    B b;
    C c;
    E e;
    a = new;
    b = new;
    $display("%0d %0d %0d %0d %0d", $bits(a.w), $bits(b.w), $bits(c), $bits(e), E1);
  endfunction
  initial #2 run();
  initial begin : p
    typedef V #($bits(A)) A;
    typedef W #(B) B;
    typedef type(C) C;
    typedef enum E { E0 = 3, E1 } E;
    A a;
    B b;
    C c;
    E e;
    #3;
    a = new;
    b = new;
    $display("%0d %0d %0d %0d %0d", $bits(a.w), $bits(b.w), $bits(c), $bits(e), E1);
  end
endmodule
module top;
  Holder h = new;
  generated u ();
  procedural v ();
  typedef V #($bits(A)) A;
  typedef W #(B) B;
  typedef type(C) C;
  typedef enum E { E0 = 3, E1 } E;
  A a;
  B b;
  C c;
  E e;
  initial begin
    a = new;
    b = new;
    $display("%0d %0d %0d %0d %0d", $bits(a.w), $bits(b.w), $bits(c), $bits(e), E1);
    #4 h.run();
  end
endmodule
)",
               "5 5 5 5 4\n5 5 5 5 4\n5 5 5 5 4\n5 5 5 5 4\n5 5 5 5 4\n");
}

TEST(TypedefNamedLikeAClassSim, ANestedClassNamesTheClassBesideIt) {
  ExpectOutput(R"(class Plain;
  class T;
    int x = 7;
  endclass
  class Same;
    typedef T T;
    T a = new;
    static T b = new;
  endclass
  class Other;
    typedef T U;
    U a = new;
    static U b = new;
  endclass
  class Deep;
    class Deeper;
      typedef T T;
      T a = new;
      static T b = new;
    endclass
    Deeper d = new;
  endclass
  Same s = new;
  Other o = new;
  Deep d = new;
  function void run();
    $display("%0d %0d %0d %0d %0d %0d", s.a.x, s.b.x, o.a.x, o.b.x, d.d.a.x, d.d.b.x);
  endfunction
endclass
class Sized #(int N = 1);
  class T;
    int x = 8;
  endclass
  class Same;
    typedef T T;
    T a = new;
    static T b = new;
  endclass
  class Other;
    typedef T U;
    U a = new;
    static U b = new;
  endclass
  class Deep;
    class Deeper;
      typedef T T;
      T a = new;
      static T b = new;
    endclass
    Deeper d = new;
  endclass
  Same s = new;
  Other o = new;
  Deep d = new;
  function void run();
    $display("%0d %0d %0d %0d %0d %0d", s.a.x, s.b.x, o.a.x, o.b.x, d.d.a.x, d.d.b.x);
  endfunction
endclass
module top;
  Plain p = new;
  Sized #(3) s = new;
  initial begin
    p.run();
    s.run();
  end
endmodule
)",
               "7 7 7 7 7 7\n8 8 8 8 8 8\n");
}

TEST(TypedefNamedLikeAClassSim, AnEnumerationsBaseIsTheNearestType) {
  ExpectOutput(R"(class T;
endclass
package p;
  typedef byte T;
endpackage
module imported;
  import p::T;
  typedef enum T { X = 3, Y } U;
  U v;
  initial #1 $display("%0d %0d", $bits(v), Y);
endmodule
module generated;
  if (1) begin : g
    typedef byte T;
    typedef enum T { X = 3, Y } U;
    U v;
    initial #2 $display("%0d %0d", $bits(v), Y);
  end
endmodule
module procedural;
  function automatic void run();
    typedef byte T;
    typedef enum T { X = 3, Y } U;
    U v;
    $display("%0d %0d", $bits(v), Y);
  endfunction
  initial #3 run();
endmodule
module top;
  typedef byte T;
  typedef enum T { X = 3, Y } U;
  U v;
  imported i ();
  generated g ();
  procedural q ();
  initial $display("%0d %0d", $bits(v), Y);
endmodule
)",
               "8 4\n8 4\n8 4\n8 4\n");
}

TEST(TypedefNamedLikeAClassSim, AnImportedConstantIsNotItsType) {
  ExpectOutput(R"(package p;
  typedef enum logic [2:0] {A = 3, B} e;
endpackage
module top;
  import p::e, p::A, p::B;
  e v = A;
  initial $display("%0d %0d %0d", v, $bits(v), B);
endmodule
package q;
  class e;
    int n;
  endclass
endpackage
)",
               "3 3 4\n");
}

TEST(TypedefNamedLikeAClassSim,
     ATypeReachedThroughAParameterIsTheGivenClassesOwn) {
  ExpectOutput(R"(class K;
  typedef byte inner;
endclass
class N;
  class inner;
    int q;
  endclass
endclass
class C #(type T = K);
  typedef T::inner m;
  m v;
endclass
module top;
  C #(K) c = new;
  C #(N) d = new;
  initial begin
    c.v = 300;
    $display("%0d %0d %0d", $bits(c.v), c.v, d.v == null);
  end
endmodule
)",
               "8 44 1\n");
}

TEST(TypedefNamedLikeAClassSim, AMembersClassIsGivenTheTypedef) {
  ExpectOutput(R"(typedef logic [2:0] w_t;
class G #(type T = int);
  T v;
endclass
typedef struct {
  G #(w_t) g;
} s_t;
module top;
  s_t s;
  initial begin
    s.g = new;
    s.g.v = '1;
    $display("%0d %0d", s.g.v, $bits(s.g.v));
  end
endmodule
package q;
  class w_t;
    int n;
  endclass
endpackage
)",
               "7 3\n");
}

TEST(TypedefNamedLikeAClassSim, APortDeclaredInTheBodyTakesTheTypeAboveIt) {
  ExpectOutput(R"(class rt;
  int n;
endclass
typedef enum logic [2:0] {A = 1, B = 3} et;
module d(p, q);
  typedef real rt;
  typedef logic [3:0] at [2];
  output var rt p;
  output var at q;
  initial begin
    p = 1.5;
    q[1] = 9;
  end
endmodule
module c(.p(i));
  input et i;
  et j;
  assign j = i;
  initial #1 $display("%s", j.name());
endmodule
module top;
  real x;
  logic [3:0] y [2];
  et v = B;
  d u(x, y);
  c t(.p(v));
  initial #2 $display("%0.2f %0d", x, y[1]);
endmodule
package z;
  class at;
    int n;
  endclass
  class et;
    int n;
  endclass
endpackage
)",
               "B\n1.50 9\n");
}

TEST(TypedefNamedLikeAClassSim, ACallersNameIsReadInTheCallersScope) {
  ExpectOutput(R"(class C;
  rand int v;
endclass
module sub;
  typedef byte x;
  x y = 7;
endmodule
module top;
  typedef logic [3:0] t;
  C o = new;
  int x = 12;
  int first, second, got;
  sub u();
  initial begin
    first = o.randomize() with { v == local::t'(21); };
    got = o.v;
    second = o.randomize() with { v == local::x; };
    $display("%0d %0d %0d %0d", first, got, second, o.v);
  end
endmodule
package q;
  class t;
    int n;
  endclass
  class x;
    int n;
  endclass
endpackage
)",
               "1 5 1 12\n");
}

TEST(TypedefNamedLikeAClassSim, AnIteratorAMemberAndAPropertyKeepTheirNames) {
  ExpectOutput(R"(typedef byte inner;
typedef union tagged {
  int inner;
  byte b;
} u_t;
class C;
  rand bit [3:0] inner;
  rand bit [3:0] b;
  constraint c { inner == 5; }
endclass
module top;
  int a [3] = '{3, 1, 2};
  int q [$];
  u_t s;
  C o = new;
  int ok;
  initial begin
    q = a.find(inner) with (inner > 1);
    a.sort(inner) with (inner);
    $display("%0d %0d %0d", q.size(), a[0], a[2]);
    s = tagged inner 3;
    $display("%0d", s.inner);
    o.b = 2;
    ok = o.randomize(inner);
    $display("%0d %0d %0d", ok, o.inner, o.b);
  end
endmodule
package z;
  class inner;
    int n;
  endclass
endpackage
)",
               "2 1 3\n3\n1 5 2\n");
}

TEST(TypedefNamedLikeAClassSim, AClassOfTheStandardPackageIsNamedThroughIt) {
  ExpectOutput(R"(module top;
  typedef byte process;
  typedef byte mailbox;
  process y = 7;
  mailbox z = 4;
  std::process h;
  std::mailbox #(int) m = new;
  int sent = 9;
  int got;
  initial begin
    h = std::process::self();
    m.put(sent);
    m.get(got);
    $display("%0d %0d %0d %0d", h != null, y, z, got);
  end
endmodule
package q;
  class process;
    int n;
  endclass
  class mailbox;
    int n;
  endclass
endpackage
)",
               "1 7 4 9\n");
}

TEST(TypedefNamedLikeAClassSim, EachKindOfTypeIsReachedThroughAParameter) {
  ExpectOutput(R"(class K;
  typedef enum en;
  localparam type by = byte;
  typedef logic [3:0] ve;
  typedef enum logic [2:0] {A = 1, B = 5} en;
  int own = 9;
endclass
class N;
  class by;
  endclass
  class ve;
  endclass
  class en;
  endclass
endclass
class C #(type T = K);
  typedef T::by b_t;
  typedef T::ve v_t;
  typedef T::en e_t;
  b_t b;
  v_t v;
  e_t e;
  T k = new;
endclass
module top;
  C #(K) c = new;
  initial begin
    c.b = 300;
    c.v = 19;
    c.e = K::B;
    $display("%0d %0d %0d %0d", c.b, c.v, c.e, c.k.own);
  end
endmodule
)",
               "44 3 5 9\n");
}

TEST(TypedefNamedLikeAClassSim, ANameAfterAClassIsThatClassesOwn) {
  ExpectOutput(R"(typedef logic [3:0] tiny;
typedef class Late;
class K;
  static int prop = 6;
  localparam int n = 9;
  static function int call();
    return 4;
  endfunction
endclass
class Bare;
endclass
class D #(type B = Bare) extends B;
endclass
class C #(type T = K);
  static function int run();
    return T::call();
  endfunction
endclass
class M;
  static function int U();
    return 5;
  endfunction
endclass
class First #(type U = int);
  U u;
endclass
class Second #(type U = int);
  U u;
endclass
class E #(type T = M);
  static function int run();
    return T::U();
  endfunction
endclass
class Y;
  typedef byte inner;
endclass
class F #(type T = Y);
  typedef T::inner m;
  m v;
endclass
class A;
  typedef Late::late w;
  w v;
endclass
class Late;
  typedef byte late;
endclass
class G #(type T = int);
  typedef byte u;
endclass
class R;
  rand int v;
endclass
module other;
  typedef int call;
  typedef int prop;
  typedef int n;
endmodule
module top;
  First #(byte) i = new;
  Second #(byte) j = new;
  F #(Y) f = new;
  A a = new;
  R r = new;
  int ok;
  struct {
    G #(tiny)::u g;
    byte b;
  } s;
  initial begin
    $display("%0d %0d %0d", D#(K)::call(), D#(K)::prop, C#(K)::run());
    i.u = 300;
    j.u = 301;
    $display("%0d %0d %0d", E#(M)::run(), i.u, j.u);
    f.v = 300;
    $display("%0d %0d", f.v, $bits(f.v));
    a.v = 300;
    $display("%0d", a.v);
    s.g = 19;
    s.b = 7;
    $display("%0d %0d %0d", s.g, s.b, $bits(s));
    ok = r.randomize() with { v == local::K::n; };
    $display("%0d %0d", ok, r.v);
  end
endmodule
package z;
  class call;
  endclass
  class prop;
  endclass
  class n;
  endclass
  class tiny;
  endclass
  class inner;
  endclass
  class late;
  endclass
endpackage
)",
               "4 6 4\n5 44 45\n44 8\n44\n19 7 16\n1 9\n");
}

TEST(TypedefNamedLikeAClassSim, AScopeInFrontOfANameChoosesIt) {
  ExpectOutput(R"(package far;
  class U;
    class t;
      int x = 6;
    endclass
  endclass
endpackage
package p;
  import far::U;
  class C;
    class t;
      int x = 5;
    endclass
  endclass
  class D;
    typedef C::t near_t;
    typedef U::t far_t;
    near_t near = new;
    far_t far = new;
  endclass
  covergroup cg;
    coverpoint 1;
  endgroup
  typedef struct {
    byte b;
    cg c;
  } s_t;
endpackage
package t;
  typedef byte w;
endpackage
class G #(type T = int);
  typedef byte w;
endclass
class H #(type T = int);
  class Q;
    typedef shortint w;
  endclass
endclass
module other;
  typedef int cg;
  typedef int near_t;
  typedef int far_t;
endmodule
module top;
  t::w early = 300;
  typedef int t;
  t late = 5;
  covergroup cg;
    coverpoint 1;
  endgroup
  typedef struct {
    byte b;
    cg c;
  } own_t;
  p::D d = new;
  p::s_t s;
  own_t o;
  struct {
    G #(int)::w g;
    H #(int)::Q::w h;
  } m;
  initial begin
    $display("%0d %0d", d.near.x, d.far.x);
    $display("%0d %0d", early, late);
    m.g = 300;
    m.h = 65537;
    $display("%0d %0d", m.g, m.h);
    s.c = new;
    s.b = 3;
    o.c = new;
    o.b = 4;
    $display("%0d %0d %0d %0d", s.b, s.c != null, o.b, o.c != null);
  end
endmodule
package z;
  class t;
  endclass
  class w;
  endclass
  class cg;
  endclass
endpackage
)",
               "5 6\n44 5\n44 1\n3 1 4 1\n");
}

TEST(TypedefNamedLikeAClassSim, AQueueFormalTakesItsElementsType) {
  ExpectOutput(R"(package p;
  class C;
    int x;
    function new(int n);
      x = n;
    endfunction
  endclass
  typedef byte w;
  function automatic int own(w a [$]);
    return a[1];
  endfunction
endpackage
module other;
  typedef int C;
endmodule
module top;
  typedef shortint t;
  function automatic int first(p::C a [$]);
    return a[1].x;
  endfunction
  function automatic int second(t a [$]);
    return a[1];
  endfunction
  function automatic int third(p::w a [$]);
    return a[1];
  endfunction
  p::C x = new(4);
  p::C y = new(5);
  p::C xs [2];
  t ts [2] = '{3, 4};
  p::w ws [2] = '{5, 6};
  p::w vs [2] = '{7, 8};
  initial begin
    $display("%0d %0d %0d %0d", first({x, y}), second({65537, 65538}),
             third({300, 301}), p::own({300, 302}));
    xs[0] = new(6);
    xs[1] = new(7);
    $display("%0d %0d %0d %0d", first(xs), second(ts), third(ws), p::own(vs));
  end
endmodule
package z;
  class w;
  endclass
  class t;
  endclass
endpackage
)",
               "5 2 45 46\n7 4 6 8\n");
}

TEST(TypedefNamedLikeAClassSim, ATypeReachedThroughAParameterWithNoDefault) {
  ExpectOutput(R"(class P #(type C);
  localparam type C_t = C::inner;
  C_t y;
endclass
class Q #(type C = int);
  typedef C::inner m;
  m y;
endclass
class K;
  typedef byte inner;
endclass
class L;
  typedef shortint inner;
endclass
module other;
  typedef int inner;
endmodule
module top;
  P #(K) p = new;
  Q #(K) q = new;
  Q #(L) r = new;
  initial begin
    p.y = 300;
    q.y = 301;
    r.y = 65537;
    $display("%0d %0d", p.y, $bits(p.y));
    $display("%0d %0d", q.y, $bits(q.y));
    $display("%0d %0d", r.y, $bits(r.y));
  end
endmodule
package z;
  class inner;
  endclass
endpackage
)",
               "44 8\n45 8\n1 16\n");
}

}  // namespace
