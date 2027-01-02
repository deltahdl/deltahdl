#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_unlike_structures.h"

namespace {

TEST(TypeArgumentKindsElaboration, EnumerationsAndPackedDimensions) {
  ExpectUnlikeStructuresAt(R"(package p;
  typedef enum { A, B } e_t;
  typedef enum { C, D } f_t;
  typedef struct packed { logic a; } w_t;
  typedef w_t [1:0] v_t;
  typedef bit signed g_t;
  typedef bit h_t;
  typedef logic [7:1] m_t;
  typedef logic [7:0] n_t;
endpackage
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  import p::*;
  c_t #(e_t) a = new;
  c_t #(p::e_t) b = new;
  c_t #(f_t) c = new;
  c_t #(w_t) d = new;
  c_t #(v_t) e = new;
  c_t #(w_t [1:0]) f = new;
  c_t #(g_t) g = new;
  c_t #(h_t) h = new;
  c_t #(m_t) m = new;
  c_t #(n_t) n = new;
  c_t #(n_t [0:2]) o = new;
  initial begin
    a.s = b.s;
    e.s = f.s;
    a.s = c.s;
    d.s = e.s;
    g.s = h.s;
    m.s = n.s;
    n.s = o.s;
  end
endmodule
)",
                           {31, 32, 33, 34, 35});
}

TEST(TypeArgumentKindsElaboration, AssociativeArraysAreToldByTheirIndex) {
  ExpectUnlikeStructuresAt(R"(package p;
  class k_t;
  endclass
  typedef byte y_t;
  typedef int any_t [*];
  typedef int int_t [int];
  typedef int byte_t [y_t];
  typedef int same_t [byte];
  typedef int cls_t [k_t];
  typedef int str_t [string];
endpackage
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  import p::*;
  typedef int too_t [*];
  c_t #(any_t) a = new;
  c_t #(too_t) b = new;
  c_t #(int_t) c = new;
  c_t #(byte_t) d = new;
  c_t #(same_t) e = new;
  c_t #(cls_t) f = new;
  c_t #(str_t) g = new;
  c_t #(int) h = new;
  initial begin
    a.s = b.s;
    d.s = e.s;
    a.s = c.s;
    c.s = d.s;
    f.s = g.s;
    h.s = c.s;
  end
endmodule
)",
                           {30, 31, 32, 33});
}

TEST(TypeArgumentKindsElaboration,
     VirtualInterfacesAreToldByTheirParametersAndModport) {
  ExpectUnlikeStructuresAt(R"(interface a_if #(int W = 1);
  localparam int L = W + 1;
  parameter int P = 2;
  logic [W-1:0] v;
  modport mp(input v);
endinterface
interface b_if;
  parameter int Q = 1;
  localparam int R = Q;
  logic [Q-1:0] v;
endinterface
interface o_if #(int W = 1);
  logic [W-1:0] v;
endinterface
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  c_t #(virtual a_if #(4)) a = new;
  c_t #(virtual interface a_if #(.W(4))) b = new;
  c_t #(virtual a_if #(8)) c = new;
  c_t #(virtual a_if #(4).mp) d = new;
  c_t #(virtual b_if #(3)) e = new;
  c_t #(virtual b_if #(.Q(3))) f = new;
  c_t #(virtual b_if) g = new;
  c_t #(virtual o_if #(4)) h = new;
  initial begin
    a.s = b.s;
    e.s = f.s;
    a.s = c.s;
    a.s = d.s;
    e.s = g.s;
    a.s = h.s;
  end
endmodule
)",
                           {31, 32, 33, 34});
}

TEST(TypeArgumentKindsElaboration,
     ADerivedClassesConstantHidesTheInheritedOne) {
  ExpectUnlikeStructuresAt(R"(package p;
  typedef logic [3:0] n_t;
endpackage
class c_t #(p::n_t N = 0);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class b_t;
  localparam int K = 1;
  localparam int L = 5;
endclass
class d_t extends b_t;
  localparam int K = 2;
  c_t #(K) x = new;
  c_t #(L) y = new;
  c_t #(1) o = new;
  c_t #(2) z = new;
  c_t #(21) w = new;
endclass
class q_t #(int N = 1) extends mailbox #(int);
  typedef struct { int a; } s_t;
  s_t s;
  c_t #(N) c = new;
endclass
module t;
  d_t d = new;
  q_t #(1) q = new;
  q_t #(1) r = new;
  q_t #(2) u = new;
  initial begin
    d.x.s = d.z.s;
    d.y.s = d.w.s;
    q.s = r.s;
    q.c.s = d.o.s;
    d.x.s = d.o.s;
    d.x.s = d.y.s;
    q.s = u.s;
    q.c.s = u.c.s;
  end
endmodule
)",
                           {35, 36, 37, 38});
}

TEST(TypeArgumentKindsElaboration, QueuesStdClassesAndValuesAreToldApart) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t;
endclass
class v_t #(type T = int, T V = 0);
endclass
class r_t #(int N);
endclass
interface a_if;
endinterface
module t;
  int f [3];
  typedef int q_t [$];
  typedef byte y_t [$];
  typedef int p_t [process];
  typedef int s_t [semaphore];
  typedef int u_t [std::process];
  c_t #(type(f.unique())) a = new;
  c_t #(q_t) b = new;
  c_t #(y_t) c = new;
  c_t #(p_t) d = new;
  c_t #(u_t) e = new;
  c_t #(s_t) g = new;
  c_t #(v_t #(k_t, null)) h = new;
  c_t #(v_t #(k_t, null)) i = new;
  c_t #(v_t #(byte, 3)) j = new;
  c_t #(v_t #(byte, 259)) k = new;
  c_t #(v_t #(byte, 4)) l = new;
  c_t #(r_t #(1)) m = new;
  c_t #(r_t #(2)) n = new;
  c_t #(virtual a_if) o = new;
  initial begin
    a.s = b.s;
    d.s = e.s;
    h.s = i.s;
    j.s = k.s;
    a.s = c.s;
    d.s = g.s;
    h.s = j.s;
    j.s = l.s;
    m.s = n.s;
    o.s = d.s;
  end
endmodule
)",
                           {39, 40, 41, 42, 43, 44});
}

TEST(TypeArgumentKindsElaboration, BoundsGivenByTheBitsOfATypeAreAccepted) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
class v_t #(type T = int, T V = 0);
endclass
module t;
  typedef logic [$bits(p_t)-1:0] l_t;
  typedef logic [0:$bits(p_t)-1] r_t;
  typedef struct packed { l_t m; logic n; } s_t;
  typedef enum logic [$bits(p_t)-1:0] { A, B } e_t;
  typedef enum logic { C, D } f_t;
  typedef f_t [$bits(p_t)-1:0] g_t;
  typedef p_t [$bits(p_t)-1:0] h_t;
  typedef int i_t [$bits(p_t)];
  typedef int j_t [8];
  l_t l;
  r_t r;
  s_t s;
  e_t e;
  g_t g;
  h_t h;
  i_t i;
  int k;
  c_t #(l_t) a1 = new;
  c_t #(logic [7:0]) a2 = new;
  c_t #(i_t) b1 = new;
  c_t #(j_t) b2 = new;
  c_t #(type(l | l)) d1 = new;
  c_t #(type(l | l)) d2 = new;
  c_t #(type(r | r)) e1 = new;
  c_t #(type(r | r)) e2 = new;
  c_t #(type(s | s)) f1 = new;
  c_t #(type(s | s)) f2 = new;
  c_t #(type(e | e)) g1 = new;
  c_t #(type(e | e)) g2 = new;
  c_t #(type(g | g)) h1 = new;
  c_t #(type(g | g)) h2 = new;
  c_t #(type(h | h)) i1 = new;
  c_t #(type(h | h)) i2 = new;
  c_t #(type(i.sum() + k)) j1 = new;
  c_t #(type(i.sum() + k)) j2 = new;
  c_t #(v_t #(l_t, 5)) k1 = new;
  c_t #(v_t #(l_t, 5)) k2 = new;
  c_t #(v_t #(r_t, 5)) l1 = new;
  c_t #(v_t #(r_t, 5)) l2 = new;
  initial begin
    a1.s = a2.s;
    a2.s = a1.s;
    b1.s = b2.s;
    b2.s = b1.s;
    d1.s = d2.s;
    e1.s = e2.s;
    f1.s = f2.s;
    g1.s = g2.s;
    h1.s = h2.s;
    i1.s = i2.s;
    j1.s = j2.s;
    k1.s = k2.s;
    l1.s = l2.s;
  end
endmodule
)",
                           {});
}

TEST(TypeArgumentKindsElaboration, AnArgumentThatIsNoTypeIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class r_t #(int N);
endclass
interface a_if;
endinterface
module t;
  c_t #(3) a = new;
  c_t #(r_t) b = new;
  c_t #(virtual gone_if) c = new;
  c_t #(int) x = new;
  c_t #(r_t #(1)) y = new;
  c_t #(virtual a_if) z = new;
  initial begin
    a.s = x.s;
    x.s = a.s;
    b.s = y.s;
    c.s = z.s;
    z.s = c.s;
  end
endmodule
)",
               f, "t");
  const auto& d = f.diag.Diagnostics();
  EXPECT_EQ(f.diag.ErrorCount(), 3U);
  EXPECT_TRUE(ReportedError(d,
                            "parameter value assignment for type parameter 'T' "
                            "of 'c_t' does not name a type",
                            10, "6.20.3"));
  EXPECT_TRUE(
      ReportedError(d,
                    "parameterized class 'r_t' has no default specialization; "
                    "parameter 'N' has no default value",
                    11, "8.25"));
  EXPECT_TRUE(ReportedError(
      d, "unknown interface 'gone_if' in virtual interface declaration", 12,
      "25.9"));
}

TEST(TypeArgumentKindsElaboration, AMemberOfAPortLeftUnconnectedIsNotJudged) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct { int a; } u_t;
interface a_if;
  parameter type T = u_t;
  T v;
endinterface
module m(a_if p);
  u_t z;
  initial p.v = z;
endmodule
module t;
  a_if x();
  m i(x);
  m j();
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'p' of module 'm' cannot be left unconnected", 13,
      "23.3.3.4"));
}

TEST(TypeArgumentKindsElaboration,
     UnionsMailboxesAndUntypedValuesAreToldApart) {
  ExpectUnlikeStructuresAt(R"(typedef union { int a; byte b; } u_t;
typedef union { int a; byte b; } v_t;
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class n_t #(N = 1);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class h_t #(bit [3:0] M = 3);
  n_t #(M) x = new;
  n_t #(M) y = new;
  n_t #(M + 1) z = new;
endclass
module t;
  c_t #(u_t) a1 = new;
  c_t #(u_t) b1 = new;
  c_t #(v_t) n1 = new;
  c_t #(mailbox) a2 = new;
  c_t #(mailbox) b2 = new;
  c_t #(mailbox #(int)) n2 = new;
  h_t #(4) h = new;
  initial begin
    a1.s = b1.s;
    a2.s = b2.s;
    h.x.s = h.y.s;
    a1.s = n1.s;
    a2.s = n2.s;
    h.x.s = h.z.s;
  end
endmodule
)",
                           {28, 29, 30});
}

TEST(TypeArgumentKindsElaboration, AConstantNamedThroughAClassIsAccepted) {
  ExpectUnlikeStructuresAt(R"(package p;
  typedef logic [3:0] n_t;
endpackage
class q_t #(int N = 1);
  localparam int K = N;
endclass
class r_t;
  localparam int K = 2;
endclass
class c_t #(int N = 0);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class d_t #(type T = int, p::n_t K = 3);
  typedef struct { T a; } s_t;
endclass
module t;
  c_t #($unit::r_t::K) a1 = new;
  c_t #($unit::r_t::K) b1 = new;
  c_t #(q_t #(3)::K) a2 = new;
  c_t #(q_t #(3)::K) b2 = new;
  d_t #(byte, 2)::s_t a3;
  d_t #(byte, 18)::s_t b3;
  d_t #(byte, 4)::s_t n3;
  initial begin
    a1.s = b1.s;
    a2.s = b2.s;
    a3 = b3;
    a3 = n3;
  end
endmodule
)",
                           {29});
}

TEST(TypeArgumentKindsElaboration,
     AnUnadornedClassNamedFromOutsideIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
  typedef struct { int a; } s_t;
  s_t s;
endclass

module t;
  c_t #(c_t::s_t) x = new;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unadorned name 'c_t' used as scope resolution "
                            "prefix for parameterized class",
                            11, "8.25.1"));
}

TEST(TypeArgumentKindsElaboration,
     DISABLED_TheBitsOfATypeReferenceAreAnArgumentsValue) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
endclass
module t;
  c_t #(k_t #($bits(type(logic [6:0])))) x = new;
  c_t #(k_t #(8)) y = new;
  initial x.s = y.s;
endmodule
)",
                           {10});
}

TEST(PackedArrayOfAStructureAsAnArgument, HasItsOwnSignAndThatOfItsElements) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { T a; } u_t;
  u_t u;
endclass
module t;
  typedef struct packed signed { logic [1:0] a; } one_t;
  struct packed signed { logic [1:0] a; } [1:0] n;
  one_t [1:0] m;
  c_t #(logic signed [3:0]) sfour = new;
  c_t #(logic [3:0]) four = new;
  c_t #(logic signed [1:0]) stwo = new;
  c_t #(logic [1:0]) two = new;
  c_t #(type(n)) a = new;
  c_t #(type(n)) b = new;
  c_t #(type(n + n)) c = new;
  c_t #(type(n[1] + n[0])) d = new;
  c_t #(type(m + m)) e = new;
  c_t #(type(m[1] + m[0])) f = new;
  initial begin
    a.u = b.u;
    sfour.u = c.u;
    two.u = d.u;
    four.u = e.u;
    stwo.u = f.u;
    four.u = c.u;
    stwo.u = d.u;
    sfour.u = e.u;
    two.u = f.u;
  end
endmodule
)",
                           {25, 26, 27, 28});
}

TEST(PackedArrayOfAStructureAsAParameter, HoldsTheBitsOfAllItsElements) {
  ExpectUnlikeStructuresAt(
      R"(class v_t #(parameter struct packed { logic [1:0] a; } [1:0] P = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  v_t #(4'b1001) a = new;
  v_t #(8'b0001_1001) b = new;
  v_t #(4'b0001) c = new;
  initial begin
    a.u = b.u;
    b.u = a.u;
    a.u = c.u;
  end
endmodule
)",
      {12});
}

}  // namespace
