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

}  // namespace
