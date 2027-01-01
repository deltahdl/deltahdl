#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_unlike_structures.h"

namespace {

TEST(ClassConstantArgumentElaboration,
     AnArgumentWrittenInAClassReadsItsConstants) {
  ExpectUnlikeStructuresAt(R"(class c_t #(int K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class g_t #(int P = 1);
  c_t #(P) x = new;
  c_t #(1) y = new;
  c_t #(2) z = new;
endclass
module t;
  g_t #(1) g = new;
  g_t #(2) h = new;
  initial begin
    g.x.u = g.y.u;
    h.x.u = h.z.u;
    g.x.u = h.y.u;
    g.x.u = g.z.u;
    h.x.u = h.y.u;
    g.x.u = h.x.u;
  end
endmodule
)",
                           {17, 18, 19});
  ExpectUnlikeStructuresAt(R"(package q;
  class c_t #(int K = 0);
    typedef struct { int a; } u_t;
    u_t u;
  endclass
endpackage
package p;
  import q::c_t;
  parameter int M = 2;
  class e_t;
    c_t #(M) x = new;
    c_t #(1) y = new;
    c_t #(2) z = new;
    function void mix();
      x.u = z.u;
      x.u = y.u;
    endfunction
  endclass
endpackage
import q::c_t;
parameter int N = 2;
class d_t;
  c_t #(N) x = new;
  c_t #(1) y = new;
  c_t #(2) z = new;
  function void mix();
    x.u = z.u;
    x.u = y.u;
  endfunction
endclass
class l_t;
  localparam int L = 2;
  c_t #(L) x = new;
  c_t #(1) y = new;
  c_t #(2) z = new;
  function void mix();
    x.u = z.u;
    x.u = y.u;
  endfunction
endclass
module t;
  parameter int R = 2;
  class m_t;
    c_t #(R) x = new;
    c_t #(1) y = new;
    c_t #(2) z = new;
    function void mix();
      x.u = z.u;
      x.u = y.u;
    endfunction
  endclass
  p::e_t e = new;
  d_t d = new;
  l_t l = new;
  m_t m = new;
  initial begin
    e.x.u = d.x.u;
    l.x.u = m.x.u;
    e.x.u = l.y.u;
  end
endmodule
)",
                           {16, 28, 38, 49, 59});
}

TEST(ClassConstantArgumentElaboration,
     ARangeOfAPackagesTypeReadsThePackagesConstant) {
  ExpectUnlikeStructuresAt(R"(package p;
  parameter int W = 4;
  typedef logic [W-1:0] w_t;
endpackage
class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  import p::w_t;
  localparam int W = 8;
  c_t #(w_t) x;
  c_t #(p::w_t) y;
  c_t #(logic [3:0]) z;
  c_t #(logic [W-1:0]) o;
  c_t#(w_t)::u_t v;
  initial begin
    x = new;
    y = new;
    z = new;
    o = new;
    x.u = y.u;
    v = y.u;
    v = z.u;
    x.u = o.u;
    v = o.u;
  end
endmodule
)",
                           {25, 26});
}

TEST(ClassConstantArgumentElaboration, APackagesFunctionsAndImportsAreRead) {
  ExpectUnlikeStructuresAt(R"(package q;
  parameter int N = 2;
  parameter int O = 2;
endpackage
package p;
  import q::N;
  import q::*;
  function automatic int two();
    return 2;
  endfunction
  class c_t #(int K = 0);
    typedef struct { int a; } u_t;
    u_t u;
  endclass
  class g_t;
    c_t #(two()) f = new;
    c_t #(N) n = new;
    c_t #(O) o = new;
    c_t #(1) y = new;
    c_t #(2) z = new;
    function void take();
      z.u = f.u;
      z.u = n.u;
      z.u = o.u;
      y.u = f.u;
      y.u = n.u;
      y.u = o.u;
    endfunction
  endclass
endpackage
module t;
  p::g_t g = new;
  initial g.take();
endmodule
)",
                           {25, 26, 27});
}

TEST(ClassConstantArgumentElaboration,
     AnInheritedConstantIsReadInTheBaseClasssSpecialization) {
  ExpectUnlikeStructuresAt(R"(class c_t #(int K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class g_t #(int P = 1);
  localparam int L = P + 1;
  c_t #(P) x = new;
  c_t #(L) w = new;
endclass
class h_t #(int Q = 1) extends g_t #(Q);
  c_t #(L) v = new;
endclass
class o_t;
  class i_t #(int R = 1);
    c_t #(R) x = new;
  endclass
  i_t #(2) i = new;
endclass
module t;
  h_t #(2) h = new;
  o_t o = new;
  c_t #(1) y = new;
  c_t #(2) z = new;
  c_t #(3) k = new;
  initial begin
    z.u = h.x.u;
    k.u = h.w.u;
    k.u = h.v.u;
    z.u = o.i.x.u;
    y.u = h.x.u;
    z.u = h.w.u;
    z.u = h.v.u;
    y.u = o.i.x.u;
  end
endmodule
)",
                           {30, 31, 32, 33});
}

TEST(ClassConstantArgumentElaboration,
     ATypeArgumentReadsTheConstantsOfItsClass) {
  ExpectUnlikeStructuresAt(R"(typedef logic [3:0] nib_t;
class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class d_t #(int K = 0);
endclass
class g_t #(int P = 1);
  typedef logic [P-1:0] w_t;
  c_t #(logic [P-1:0]) x = new;
  c_t #(w_t) w = new;
  c_t #(nib_t [P-1:0]) n = new;
  c_t #(d_t #(P)) d = new;
endclass
module t;
  g_t #(8) g = new;
  g_t #(2) h = new;
  c_t #(logic [7:0]) eight = new;
  c_t #(logic [1:0]) two = new;
  c_t #(logic [1:0][3:0]) nibbles = new;
  c_t #(d_t #(8)) of_eight = new;
  initial begin
    eight.u = g.x.u;
    eight.u = g.w.u;
    two.u = h.w.u;
    nibbles.u = h.n.u;
    of_eight.u = g.d.u;
    eight.u = h.x.u;
    two.u = g.w.u;
    nibbles.u = g.n.u;
    of_eight.u = h.d.u;
  end
endmodule
)",
                           {28, 29, 30, 31});
}

TEST(ClassConstantArgumentElaboration, ACircularBaseClassEndsTheSearch) {
  ElabFixture f;
  ElaborateSrc(R"(typedef class b_t;
class c_t #(int K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class a_t #(int P = 1) extends b_t;
  c_t #(P) x = new;
  c_t #(2) y = new;
endclass
class b_t extends a_t;
endclass
module t;
  a_t a = new;
  initial a.x.u = a.y.u;
endmodule
)",
               f, "t");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'a_t' inherits from itself", 6, "8.13"));
}

TEST(SpecializationArgumentElaboration,
     VirtualInterfacesAreToldByParametersAndModport) {
  ExpectUnlikeStructuresAt(R"(interface a_if #(int W = 1);
  logic [W-1:0] v;
  modport in_mp(input v);
  modport out_mp(output v);
endinterface
class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(virtual a_if #(1)) a = new;
  c_t #(virtual a_if) b = new;
  c_t #(virtual a_if #(2)) c = new;
  c_t #(virtual a_if #(1).in_mp) d = new;
  c_t #(virtual a_if.in_mp) e = new;
  c_t #(virtual a_if #(1).out_mp) f = new;
  initial begin
    a.u = b.u;
    d.u = e.u;
    a.u = c.u;
    a.u = d.u;
    d.u = f.u;
  end
endmodule
)",
                           {20, 21, 22});
  ExpectUnlikeStructuresAt(R"(package p;
  parameter int N = 2;
endpackage
parameter int U = 2;
interface body_if;
  parameter int W = 2;
  parameter type T = byte;
  T v;
  logic [W-1:0] w;
endinterface
interface default_if #(localparam int A = U, parameter int W = A);
  logic [W-1:0] v;
endinterface
interface import_if import p::*; #(int W = N);
  logic [W-1:0] v;
endinterface
class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class g_t #(int P = 1);
  c_t #(virtual body_if #(P)) x = new;
endclass
module t;
  g_t #(2) g = new;
  g_t #(3) h = new;
  c_t #(virtual body_if) a = new;
  c_t #(virtual body_if #(2, byte)) b = new;
  c_t #(virtual body_if #(.T(int))) c = new;
  c_t #(virtual default_if) d = new;
  c_t #(virtual default_if #(2)) e = new;
  c_t #(virtual default_if #(3)) f = new;
  c_t #(virtual import_if) i = new;
  c_t #(virtual import_if #(2)) j = new;
  c_t #(virtual import_if #(1)) k = new;
  initial begin
    a.u = b.u;
    a.u = g.x.u;
    d.u = e.u;
    i.u = j.u;
    a.u = c.u;
    a.u = h.x.u;
    d.u = f.u;
    i.u = k.u;
    d.u = i.u;
  end
endmodule
)",
                           {41, 42, 43, 44, 45});
}

TEST(SpecializationArgumentElaboration,
     AnArgumentIsConvertedToAPackedArrayOfANamedType) {
  ExpectUnlikeStructuresAt(R"(typedef logic [3:0] nib_t;
class c_t #(nib_t [1:0] K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class d_t #(type T = int, T K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(1) a;
  c_t #(257) b;
  c_t #(17) c;
  c_t#(513)::u_t v;
  d_t #(logic [3:0], 1) d;
  d_t #(logic [3:0], 17) e;
  d_t #(logic [7:0], 1) f;
  d_t #(logic [7:0], 257) g;
  d_t #(logic [7:0], 17) h;
  initial begin
    a = new;
    b = new;
    c = new;
    d = new;
    e = new;
    f = new;
    g = new;
    h = new;
    a.u = b.u;
    v = b.u;
    d.u = e.u;
    f.u = g.u;
    a.u = c.u;
    v = c.u;
    d.u = f.u;
    f.u = h.u;
  end
endmodule
)",
                           {33, 34, 35, 36});
  ExpectUnlikeStructuresAt(R"(package p;
  parameter int W = 8;
  typedef logic [W-1:0] w_t;
endpackage
typedef logic [3:0] nib_t;
typedef struct packed { logic [1:0] a, b; } pair_t;
class c_t #(type T = nib_t, int N = 2, T [N-1:0] K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class s_t #(int N = 1, nib_t [N-1:0] K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class r_t #(pair_t [1:0] K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class q_t #(p::w_t K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  localparam int W = 4;
  r_t #(1) k = new;
  r_t #(257) l = new;
  r_t #(17) m = new;
  q_t #(1) n = new;
  q_t #(257) o = new;
  q_t #(17) q = new;
  c_t #(nib_t, 2, 1) a = new;
  c_t #(nib_t, 2, 257) b = new;
  c_t #(nib_t, 2, 17) c = new;
  c_t #(nib_t, 1, 1) d = new;
  c_t #(nib_t, 1, 17) e = new;
  s_t #(2, 1) f = new;
  s_t #(2, 257) g = new;
  s_t #(2, 17) h = new;
  s_t #(1, 1) i = new;
  s_t #(1, 17) j = new;
  initial begin
    a.u = b.u;
    d.u = e.u;
    f.u = g.u;
    i.u = j.u;
    k.u = l.u;
    n.u = o.u;
    k.u = m.u;
    n.u = q.u;
    a.u = c.u;
    f.u = h.u;
  end
endmodule
)",
                           {48, 49, 50, 51});
}

TEST(SpecializationArgumentElaboration,
     ATypeOperatorStandsForTheTypeOfItsOperand) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class m_t;
  c_t #(type(this)) own = new;
endclass
module t;
  typedef logic [3:0] nib_t;
  byte b;
  logic [2:0] s;
  nib_t n;
  nib_t rows[2];
  m_t m = new;
  c_t #(byte) x = new;
  c_t #(nib_t) y = new;
  c_t #(m_t) z = new;
  c_t #(type(b)) c = new;
  c_t #(type(byte)) d = new;
  c_t #(type(nib_t)) e = new;
  c_t #(type(rows[0])) f = new;
  c_t #(type(s + n)) g = new;
  c_t #(type(n + s)) h = new;
  initial begin
    x.u = c.u;
    x.u = d.u;
    y.u = e.u;
    y.u = f.u;
    g.u = h.u;
    z.u = m.own.u;
    y.u = c.u;
    y.u = d.u;
    x.u = e.u;
    x.u = f.u;
    x.u = g.u;
    x.u = m.own.u;
  end
endmodule
)",
                           {31, 32, 33, 34, 35, 36});
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  typedef int queue_t[$];
  typedef int four_t[4];
  int numbers[4];
  int rows[3][4];
  c_t #(queue_t) q = new;
  c_t #(four_t) f = new;
  c_t #(type(numbers)) n = new;
  c_t #(type(rows[0])) r = new;
  c_t #(type(numbers.find(each) with (each > 1))) g = new;
  initial begin
    f.u = n.u;
    f.u = r.u;
    q.u = g.u;
    q.u = n.u;
    f.u = g.u;
  end
endmodule
)",
                           {19, 20});
}

TEST(SpecializationArgumentElaboration,
     ATypeOperatorStandsForTheTypeOfAnExpression) {
  ExpectUnlikeStructuresAt(R"(package k;
  typedef logic [2:0] tri_t;
endpackage
class c_t #(type T = int);
  typedef struct { T a; } u_t;
  u_t u;
endclass
module m #(int P = 6);
  typedef enum logic [2:0] {A, B} e_t;
  typedef logic one_t;
  typedef enum one_t [2:0] {C, D} f_t;
  typedef struct packed { k::tri_t h; e_t [1:0] l; } p_t;
  typedef union packed { logic [3:0] x; logic [1:0][1:0] y; } q_t;
  logic [2:0] s;
  logic [3:0] n;
  bit [3:0] b;
  logic signed [3:0] g;
  logic [1:-2] d;
  shortreal r;
  e_t e;
  e_t [1:0] ee;
  f_t f;
  p_t p;
  p_t [1:0] pp;
  q_t q;
  typedef type(s + n) sum_t;
  var type(s + n) w;
  c_t #(logic [2:0]) three = new;
  c_t #(logic [3:0]) four = new;
  c_t #(logic [5:0]) six = new;
  c_t #(logic [8:0]) nine = new;
  c_t #(logic signed [3:0]) sfour = new;
  c_t #(shortreal) sreal = new;
  c_t #(e_t) enums = new;
  c_t #(p_t) parts = new;
  c_t #(type(n[P-4:0])) c1 = new;
  c_t #(type({s, n})) c2 = new;
  c_t #(type(e + s)) c3 = new;
  c_t #(type(f + s)) c4 = new;
  c_t #(type(ee + s)) c5 = new;
  c_t #(type(p + s)) c6 = new;
  c_t #(type(pp + s)) c7 = new;
  c_t #(type(q + s)) c8 = new;
  c_t #(type(d + s)) c9 = new;
  c_t #(type(r + n)) c10 = new;
  c_t #(type(signed'(n))) c11 = new;
  c_t #(type(P'(n))) c12 = new;
  c_t #(type(e_t'(n))) c13 = new;
  c_t #(type(const'(p))) c14 = new;
  c_t #(type(type(n)'(s))) c15 = new;
  c_t #(type(k::tri_t'(n))) c16 = new;
  c_t #(type(k::tri_t'(n) + b)) c17 = new;
  c_t #(sum_t) c18 = new;
  c_t #(type(s + n)) c19 = new;
  c_t #(type(w)) c20 = new;
  c_t #(type(w + n)) c21 = new;
  c_t #(type(g + g)) c22 = new;
  c_t #(type(b + b)) c23 = new;
  c_t #(type(n[0])) c24 = new;
  initial begin
    sreal.u = c10.u;
    sfour.u = c11.u;
    six.u = c12.u;
    enums.u = c13.u;
    parts.u = c14.u;
    four.u = c15.u;
    three.u = c16.u;
    c18.u = c19.u;
    c18.u = c20.u;
    four.u = c1.u;
    four.u = c2.u;
    four.u = c3.u;
    enums.u = c3.u;
    four.u = c4.u;
    three.u = c5.u;
    three.u = c6.u;
    nine.u = c7.u;
    three.u = c8.u;
    three.u = c9.u;
    four.u = c10.u;
    four.u = c11.u;
    four.u = c12.u;
    three.u = c13.u;
    nine.u = c14.u;
    three.u = c17.u;
    three.u = c20.u;
    three.u = c21.u;
    four.u = c22.u;
    four.u = c23.u;
    four.u = c24.u;
  end
endmodule
module t;
  m i ();
endmodule
)",
                           {70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
                            81, 82, 83, 84, 85, 86, 87, 88, 89, 90});
}

TEST(SpecializationArgumentElaboration,
     ATypeOperatorStandsForTheTypeOfAReduction) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { T a; } u_t;
  u_t u;
endclass
module t;
  typedef logic [3:0] nib_t;
  typedef struct packed { nib_t f; logic g; } p_t;
  nib_t fixed[-1:1];
  nib_t rows[2][3];
  p_t pairs[2];
  p_t x;
  logic [6:0] s;
  logic [1:0] item;
  c_t #(logic [1:0]) two = new;
  c_t #(nib_t) four = new;
  c_t #(logic [4:0]) five = new;
  c_t #(type(fixed.sum with (item + s))) c1 = new;
  c_t #(type(fixed.sum with (s + item))) c2 = new;
  c_t #(type(fixed.sum with (item + item))) c3 = new;
  c_t #(type(rows[0].sum with (item + s))) c4 = new;
  c_t #(type(fixed[0] + s)) c5 = new;
  c_t #(type(pairs.sum with (item.f + item.f))) c6 = new;
  c_t #(type(fixed.sum with (item + x.f))) c7 = new;
  c_t #(type(pairs.sum with (item + x.g))) c8 = new;
  initial begin
    c1.u = c2.u;
    four.u = c1.u;
    two.u = c3.u;
    four.u = c4.u;
    four.u = c5.u;
    five.u = c6.u;
    five.u = c7.u;
    four.u = c8.u;
  end
endmodule
)",
                           {27, 28, 29, 30, 31, 32, 33});
}

TEST(TypeParameterStructureElaboration,
     ATypeParameterOfEachPlaceIsJudgedByItsType) {
  ExpectUnlikeStructuresAt(R"(package p;
  typedef struct { int a; } u_t;
  typedef struct { int a; } w_t;
endpackage
module m #(int W = 1);
  parameter type T = p::u_t;
  T x;
  p::u_t y;
  p::w_t z;
  initial x = y;
  initial x = z;
endmodule
module t;
  m #(2) i ();
endmodule
)",
                           {11});
  ExpectUnlikeStructuresAt(R"(typedef struct { int a; } u_t;
typedef struct { int a; } w_t;
parameter type C = u_t;
module t;
  C x;
  u_t y;
  w_t z;
  if (1) begin : g
    parameter type T = u_t;
    T v;
    initial v = y;
    initial v = z;
  end
  initial begin
    x = y;
    x = z;
    g.v = y;
    g.v = z;
  end
endmodule
)",
                           {12, 16, 18});
  ExpectUnlikeStructuresAt(R"(typedef struct { int a; } u_t;
typedef struct { int a; } w_t;
class c_t #(int K = 0);
  parameter type T = u_t;
  T v;
  function void f(u_t y, w_t z);
    v = y;
    v = z;
  endfunction
endclass
class d_t;
  parameter type T = u_t;
  T v;
endclass
module t;
  c_t h;
  d_t k;
  u_t y;
  w_t z;
  initial begin
    h = new;
    k = new;
    h.v = y;
    h.v = z;
    k.v = y;
    k.v = z;
  end
endmodule
)",
                           {8, 24, 26});
  ExpectUnlikeStructuresAt(R"(package p;
  typedef struct { int a; } u_t;
  typedef struct { int a; } w_t;
  parameter type T = u_t;
  T v;
endpackage
module t;
  p::T x;
  p::u_t y;
  p::w_t z;
  initial begin
    x = y;
    x = z;
    p::v = y;
    p::v = z;
  end
endmodule
)",
                           {13, 15});
}

TEST(TypeParameterStructureElaboration, ATypeParameterIsJudgedInEachInstance) {
  ExpectUnlikeStructuresAt(R"(package p;
  typedef struct { int a; } u_t;
  typedef struct { int a; } w_t;
endpackage
module m;
  parameter type T = p::u_t;
  T x;
  p::w_t z;
  initial x = z;
endmodule
module t;
  m #(.T(p::w_t)) i ();
  m j ();
endmodule
)",
                           {9});
}

TEST(TypeParameterStructureElaboration,
     ATypeParameterIsJudgedInADefaultSpecialization) {
  ExpectUnlikeStructuresAt(R"(typedef struct { int a; } u_t;
typedef struct { int a; } w_t;
class c_t #(type T = u_t);
  T v;
  function void f(w_t z);
    v = z;
  endfunction
endclass
module t;
  c_t h = new;
  w_t z;
  initial h.f(z);
endmodule
)",
                           {6});
}

TEST(SpecializationArgumentElaboration,
     AStructureIsToldByTheTypeArgumentThatNamesIt) {
  ExpectUnlikeStructuresAt(R"(typedef struct { int a; } s_t;
typedef struct { int a; } r_t;
typedef s_t q_t;
class c_t #(type T = int);
  typedef struct { int a; } u_t;
endclass
module t;
  c_t#(s_t)::u_t v;
  c_t#(q_t)::u_t w;
  c_t#(r_t)::u_t x;
  initial begin
    v = w;
    w = v;
    v = x;
    x = w;
  end
endmodule
)",
                           {14, 15});
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(int) x, z;
  c_t #(byte) y;
  initial begin
    x = new;
    y = new;
    z = new;
    x.u = z.u;
    x.u = y.u;
    y.u = z.u;
  end
endmodule
)",
                           {13, 14});
}

TEST(SpecializationArgumentElaboration,
     AStructureIsOfTheSpecializationWrittenLast) {
  ElabFixture f;
  ElaborateSrc(R"(class c_t #(type T = int);
  typedef struct { T a; } s_t;
  typedef c_t #(byte)::s_t u_t;
endclass
module t;
  c_t #(int)::u_t x;
  c_t #(byte)::s_t y;
  c_t #(int)::s_t z;
  initial begin
    x = y;
    x = z;
  end
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment between non-equivalent aggregate types",
                            11, "6.22.2"));
}

TEST(SpecializationArgumentElaboration, AMailboxsTypeIsPartOfATypeArgument) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  c_t #(mailbox #(int)) x = new;
  c_t #(mailbox #(int)) y = new;
  c_t #(mailbox #(byte)) z = new;
  initial begin
    x.s = y.s;
    x.s = z.s;
  end
endmodule
)",
                           {11});
}

}  // namespace
