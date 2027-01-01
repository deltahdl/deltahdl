#include <gtest/gtest.h>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"
#include "helpers_unlike_structures.h"

using namespace delta;

namespace {

TEST(ParameterizedDataTypesElab, ClassTypedefTakesTheSpecializationsParams) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  class C #(parameter type T = logic, parameter SIZE = 1);\n"
      "    typedef logic [SIZE-1:0] t_vector;\n"
      "    typedef T t_array [SIZE-1:0];\n"
      "  endclass\n"
      "  typedef logic [7:0] t_t0;\n"
      "  C#(t_t0,3)::t_vector v0;\n"
      "  C#(t_t0,3)::t_array a0;\n"
      "  initial a0[0] = 200;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const RtlirVariable* v0 = FindVar(design, "t", "v0");
  ASSERT_NE(v0, nullptr);
  EXPECT_EQ(v0->width, 3u);
  const RtlirVariable* a0 = FindVar(design, "t", "a0");
  ASSERT_NE(a0, nullptr);
  EXPECT_EQ(a0->width, 8u);
  EXPECT_EQ(a0->unpacked_size, 3u);
}

TEST(ParameterizedDataTypesElab, ClassTypedefTakesDefaultsAndNamedArgs) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  class C #(parameter type T = logic, parameter SIZE = 1);\n"
      "    typedef T t_array [SIZE-1:0];\n"
      "  endclass\n"
      "  C#(.SIZE(5))::t_array a1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const RtlirVariable* a1 = FindVar(design, "t", "a1");
  ASSERT_NE(a1, nullptr);
  EXPECT_EQ(a1->width, 1u);
  EXPECT_EQ(a1->unpacked_size, 5u);
}

TEST(ParameterizedDataTypesElab, VirtualParameterizedClassIsNotConstructed) {
  ElabFixture f;
  ElaborateSrc(
      "virtual class C#(parameter type T = logic, parameter SIZE = 1);\n"
      "  typedef logic [SIZE-1:0] t_vector;\n"
      "endclass\n"
      "module top;\n"
      "  C#(int, 2) h;\n"
      "  C#(int, 2)::t_vector v;\n"
      "  initial h = new;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot construct object of abstract class", 7,
                            "8.21"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "", 6, "8.21"));
}

TEST(ParameterizedDataTypeElaboration, TypedefsThatRestOnOthersAreAccepted) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C #(int N = 2);\n"
      "  localparam int K = 3;\n"
      "  typedef logic [3:0] t;\n"
      "  typedef t [1:0] u;\n"
      "  typedef struct packed { t [1:0] f; } s;\n"
      "  typedef int a [K-1:0];\n"
      "  typedef int r [2];\n"
      "  typedef r q [3];\n"
      "endclass\n"
      "module m;\n"
      "  C#(5)::u v;\n"
      "  C#(5)::s w;\n"
      "  C#(5)::a x;\n"
      "  C#(5)::q y;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  for (const char* name : {"v", "w"}) {
    const auto* var = FindVar(design, "m", name);
    ASSERT_NE(var, nullptr) << name;
    EXPECT_EQ(var->width, 8U) << name;
  }
}

TEST(ParameterizedDataTypeElaboration,
     ATypedefGivenToAClassKeepsItsSpecializationsValue) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class h_t #(type T = int);
  c_t #(T) c = new;
endclass
class k_t #(int N = 0);
  typedef logic [N:0] v_t;
endclass
class m_t #(int N = 0, type T = int);
endclass
class o_t #(int N = 0);
  typedef k_t #(N) v1_t;
  typedef m_t #(0, logic [N:0]) v2_t;
  typedef m_t #(0, logic [1:0][N:0]) v3_t;
  typedef m_t #(0, k_t #(N)) v4_t;
  typedef m_t #(0, k_t #(N)::v_t) v5_t;
  typedef m_t #(0, type(logic [N:0])) v6_t;
  typedef h_t #(k_t #(N)) v7_t;
endclass
module t;
  h_t #(o_t #(1)::v1_t) x1 = new;
  h_t #(o_t #(1)::v1_t) y1 = new;
  h_t #(o_t #(2)::v1_t) z1 = new;
  h_t #(o_t #(1)::v2_t) x2 = new;
  h_t #(o_t #(1)::v2_t) y2 = new;
  h_t #(o_t #(2)::v2_t) z2 = new;
  h_t #(o_t #(1)::v3_t) x3 = new;
  h_t #(o_t #(1)::v3_t) y3 = new;
  h_t #(o_t #(2)::v3_t) z3 = new;
  h_t #(o_t #(1)::v4_t) x4 = new;
  h_t #(o_t #(1)::v4_t) y4 = new;
  h_t #(o_t #(2)::v4_t) z4 = new;
  h_t #(o_t #(1)::v5_t) x5 = new;
  h_t #(o_t #(1)::v5_t) y5 = new;
  h_t #(o_t #(2)::v5_t) z5 = new;
  h_t #(o_t #(1)::v6_t) x6 = new;
  h_t #(o_t #(1)::v6_t) y6 = new;
  h_t #(o_t #(2)::v6_t) z6 = new;
  h_t #(o_t #(1)::v7_t) x7 = new;
  h_t #(o_t #(1)::v7_t) y7 = new;
  h_t #(o_t #(2)::v7_t) z7 = new;
  h_t #(m_t #(0, k_t #(1)::v_t)) x8 = new;
  h_t #(m_t #(0, k_t #(1)::v_t)) y8 = new;
  h_t #(m_t #(0, k_t #(2)::v_t)) z8 = new;
  initial begin
    x1.c.s = y1.c.s;
    x2.c.s = y2.c.s;
    x3.c.s = y3.c.s;
    x4.c.s = y4.c.s;
    x5.c.s = y5.c.s;
    x6.c.s = y6.c.s;
    x7.c.s = y7.c.s;
    x8.c.s = y8.c.s;
    x1.c.s = z1.c.s;
    x2.c.s = z2.c.s;
    x3.c.s = z3.c.s;
    x4.c.s = z4.c.s;
    x5.c.s = z5.c.s;
    x6.c.s = z6.c.s;
    x7.c.s = z7.c.s;
    x8.c.s = z8.c.s;
  end
endmodule
)",
                           {56, 57, 58, 59, 60, 61, 62, 63});
}

TEST(ParameterizedDataTypeElaboration,
     AVariableOfATypedefsSpecializationHasItsArguments) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class h_t #(type T = int);
  c_t #(T) c = new;
endclass
class k_t #(int N = 0);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class o_t #(int N = 0, type U = int);
  typedef k_t #(N) v1_t;
  typedef h_t #(k_t #(N)) v2_t;
  typedef c_t #(U) v3_t;
  typedef c_t #(logic [N:0]) v4_t;
endclass
module t;
  o_t #(1)::v1_t x1 = new;
  o_t #(1)::v1_t y1 = new;
  o_t #(2)::v1_t z1 = new;
  k_t #(1) w1 = new;
  o_t #(1)::v2_t x2 = new;
  o_t #(1)::v2_t y2 = new;
  o_t #(2)::v2_t z2 = new;
  h_t #(k_t #(1)) w2 = new;
  o_t #(1, byte)::v3_t x3 = new;
  o_t #(2, byte)::v3_t y3 = new;
  o_t #(1, int)::v3_t z3 = new;
  o_t #(1)::v4_t x4 = new;
  o_t #(1, byte)::v4_t y4 = new;
  o_t #(2)::v4_t z4 = new;
  initial begin
    x1.s = y1.s;
    x1.s = w1.s;
    x2.c.s = y2.c.s;
    x2.c.s = w2.c.s;
    x3.s = y3.s;
    x4.s = y4.s;
    x1.s = z1.s;
    x2.c.s = z2.c.s;
    x3.s = z3.s;
    x4.s = z4.s;
  end
endmodule
)",
                           {40, 41, 42, 43});
}

TEST(ParameterizedDataTypeElaboration,
     ATypedefNamesASpecializationAlreadyWritten) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
  typedef struct { int a; } s_t;
  s_t s;
endclass

class p_t #(type T = int);
endclass
class o_t #(int N = 1);
  typedef p_t #(int) v_t;
  typedef p_t #(byte) w_t;
endclass
module t;
  c_t #(p_t #(int)) y = new;
  c_t #(o_t #(1)::v_t) x = new;
  c_t #(o_t #(2)::v_t) w = new;
  c_t #(o_t #(1)::w_t) z = new;
  c_t #(p_t #(byte)) b = new;
  initial begin
    x.s = y.s;
    y.s = x.s;
    x.s = w.s;
    z.s = b.s;
    z.s = y.s;
    z.s = x.s;
  end
endmodule
)",
                           {27, 28});
}

TEST(ParameterizedDataTypeElaboration,
     ATypedefReadsAPackageATypesBitsOrAnOuterClass) {
  ExpectUnlikeStructuresAt(R"(package p;
  localparam int K = 4;
endpackage
localparam int G = 5;

class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
endclass
class q_t #(int N = 1);
  class n_t #(int W = 1);
    typedef k_t #(N) v_t;
  endclass
endclass
class o_t #(int N = 1, type T = int);
  typedef k_t #(p::K) c_t;
  typedef k_t #($unit::G) g_t;
  typedef k_t #($bits(T)) b_t;
  typedef k_t #($bits(logic [6:0])) f_t;
  typedef k_t #($bits(logic [N:0])) r_t;
  typedef q_t #(N)::n_t #(3)::v_t v_t;
endclass
module t;
  c_t #(k_t #(1)) d1 = new;
  c_t #(k_t #(2)) d2 = new;
  c_t #(k_t #(4)) d4 = new;
  c_t #(k_t #(5)) d5 = new;
  c_t #(k_t #(7)) d7 = new;
  c_t #(k_t #(8)) d8 = new;
  c_t #(o_t #(1)::c_t) c1 = new;
  c_t #(o_t #(2)::c_t) c2 = new;
  c_t #(o_t #(1)::g_t) g1 = new;
  c_t #(o_t #(2)::g_t) g2 = new;
  c_t #(o_t #(1)::f_t) f1 = new;
  c_t #(o_t #(2)::f_t) f2 = new;
  c_t #(o_t #(1, byte)::b_t) b1 = new;
  c_t #(o_t #(2, byte)::b_t) b2 = new;
  c_t #(o_t #(1)::r_t) r1 = new;
  c_t #(o_t #(2)::r_t) r2 = new;
  c_t #(c_t #(o_t #(1)::v_t)) v1 = new;
  c_t #(c_t #(o_t #(2)::v_t)) v2 = new;
  c_t #(c_t #(q_t #(1)::n_t #(3)::v_t)) n1 = new;
  c_t #(c_t #(q_t #(2)::n_t #(3)::v_t)) n2 = new;
  initial begin
    c1.s = d4.s;
    c1.s = c2.s;
    g1.s = d5.s;
    g1.s = g2.s;
    f1.s = d7.s;
    f1.s = f2.s;
    b1.s = d8.s;
    b1.s = b2.s;
    r1.s = d2.s;
    v1.s = n1.s;
    v2.s = n2.s;
    c1.s = d1.s;
    g1.s = d4.s;
    f1.s = d8.s;
  end
endmodule
)",
                           {58, 59, 60});
}

TEST(ParameterizedDataTypeElaboration,
     DISABLED_ATypedefIsToldByTheBitsItReads) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
endclass
class o_t #(type T = int);
  typedef k_t #($bits(T)) b_t;
endclass
module t;
  c_t #(o_t #(byte)::b_t) x = new;
  c_t #(o_t #(int)::b_t) y = new;
  initial x.s = y.s;
endmodule
)",
                           {13});
}

TEST(ParameterizedDataTypeElaboration,
     DISABLED_ATypedefIsToldByTheOuterClasssValue) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
endclass
class q_t #(int N = 1);
  class n_t #(int W = 1);
    typedef k_t #(N) v_t;
  endclass
endclass
module t;
  c_t #(q_t #(1)::n_t #(3)::v_t) x = new;
  c_t #(q_t #(2)::n_t #(3)::v_t) y = new;
  initial x.s = y.s;
endmodule
)",
                           {15});
}

TEST(ParameterizedDataTypeElaboration,
     ATypedefReadsTheConstantsAndArraysOfItsClass) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
endclass
class o_t #(int N = 1);
  localparam int M = N + 1;
  typedef int a_t [N];
  typedef c_t #(k_t #(M)) m_t;
  typedef c_t #(k_t #(N + M)) n_t;
  typedef c_t #(logic [M:0]) l_t;
  typedef c_t #(a_t) r_t;
endclass
module t;
  localparam int M = 7;
  typedef int a_t;
  typedef int i2_t [2];
  typedef int i3_t [3];
  o_t #(2)::m_t m = new;
  o_t #(2)::n_t n = new;
  o_t #(2)::l_t l = new;
  o_t #(2)::r_t r = new;
  c_t #(k_t #(3)) m3 = new;
  c_t #(k_t #(5)) m5 = new;
  c_t #(k_t #(7)) m7 = new;
  c_t #(logic [3:0]) l3 = new;
  c_t #(logic [7:0]) l7 = new;
  c_t #(i2_t) r2 = new;
  c_t #(i3_t) r3 = new;
  c_t #(int) i = new;
  initial begin
    m.s = m3.s;
    n.s = m5.s;
    l.s = l3.s;
    r.s = r2.s;
    m.s = m7.s;
    n.s = m3.s;
    l.s = l7.s;
    r.s = r3.s;
    r.s = i.s;
  end
endmodule
)",
                           {37, 38, 39, 40, 41});
}

TEST(ParameterizedDataTypeElaboration, ARangeReadFromATypesBitsIsAccepted) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
endclass
class o_t #(int N = 1, type T = int);
  localparam int B = $bits(T);
  typedef c_t #(logic [B-1:0]) v_t;
  typedef c_t #(logic [$bits(T)-1:0]) w_t;
  typedef c_t #(k_t #(N + $bits(T))) x_t;
endclass
module t;
  o_t #(1, byte)::v_t v = new;
  o_t #(1, byte)::w_t w = new;
  o_t #(1, byte)::x_t x = new;
  c_t #(logic [7:0]) y = new;
  c_t #(k_t #(9)) z = new;
  initial begin
    v.s = y.s;
    w.s = y.s;
    x.s = z.s;
  end
endmodule
)",
                           {});
}

TEST(ParameterizedDataTypeElaboration, ADefaultReadsTheValueOfItsClass) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
  typedef struct { int a; } s_t;
  s_t s;
endclass

class o_t #(int N = 1, type U = k_t #(N), type V = logic [N:0]);
  typedef U u_t;
  typedef V v_t;
  c_t #(U) p = new;
endclass
class e_t #(int M = 1) extends o_t #(M);
  typedef c_t #(u_t) w_t;
endclass
module t;
  c_t #(k_t #(1)) k1 = new;
  c_t #(k_t #(3)) k3 = new;
  c_t #(logic [1:0]) l1 = new;
  c_t #(logic [3:0]) l3 = new;
  c_t #(o_t #(1)::u_t) a = new;
  c_t #(o_t #(2)::u_t) b = new;
  c_t #(o_t #(3)::U) e = new;
  c_t #(o_t #(1)::v_t) m = new;
  c_t #(o_t #(2)::v_t) n = new;
  c_t #(o_t #(3)::V) o = new;
  o_t #(1) x = new;
  o_t #(2) y = new;
  c_t #(e_t #(1)::u_t) f = new;
  e_t #(1)::w_t g = new;
  initial begin
    a.s = k1.s;
    e.s = k3.s;
    m.s = l1.s;
    o.s = l3.s;
    x.p.s = k1.s;
    f.s = k1.s;
    g.s = k1.s;
    g.s = a.s;
    a.s = b.s;
    e.s = k1.s;
    m.s = n.s;
    o.s = l1.s;
    x.p.s = y.p.s;
    f.s = b.s;
  end
endmodule
)",
                           {42, 43, 44, 45, 46, 47});
}

TEST(ParameterizedDataTypeElaboration,
     ATypedefReadsTheNamesOfItsClassNotOfTheModule) {
  ExpectUnlikeStructuresAt(R"(typedef byte n_t;

class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
endclass
class b_t #(type U = int, int V = 1);
  typedef byte v_t;
endclass
class e_t #(type M = int, int L = 1) extends b_t #(M, L);
  typedef c_t #(n_t) a_t;
  typedef c_t #(v_t) d_t;
  typedef c_t #(U) f_t;
  typedef c_t #(k_t #(V)) g_t;
  typedef c_t #(logic [V:0]) h_t;
endclass
module t;
  typedef int n_t;
  typedef int v_t;
  typedef int U;
  localparam int V = 7;
  e_t #(shortint, 2)::a_t a = new;
  e_t #(shortint, 2)::d_t d = new;
  e_t #(shortint, 2)::f_t f = new;
  e_t #(shortint, 2)::g_t g = new;
  e_t #(shortint, 2)::h_t h = new;
  c_t #(byte) b = new;
  c_t #(int) i = new;
  c_t #(shortint) s = new;
  c_t #(k_t #(2)) k2 = new;
  c_t #(k_t #(7)) k7 = new;
  c_t #(logic [2:0]) l2 = new;
  c_t #(logic [7:0]) l7 = new;
  initial begin
    a.s = b.s;
    d.s = b.s;
    f.s = s.s;
    g.s = k2.s;
    h.s = l2.s;
    a.s = i.s;
    d.s = i.s;
    f.s = i.s;
    g.s = k7.s;
    h.s = l7.s;
  end
endmodule
)",
                           {42, 43, 44, 45, 46});
}

TEST(ParameterizedDataTypeElaboration,
     AValueMayBeWrittenThroughScopesAndTypeOperators) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
endclass
class q_t #(int N = 1);
  class n_t #(int W = 1);
    localparam int K = N + W;
  endclass
endclass
class o_t #(int N = 1);
  typedef k_t #(q_t #(N)::n_t #(3)::K) q3_t;
  typedef k_t #($bits(type(logic [N:0]))) n_t;
  typedef k_t #($bits(type(logic [6:0]))) v7_t;
endclass
module t;
  c_t #(k_t #(q_t #(1)::n_t #(3)::K)) a = new;
  c_t #(k_t #(q_t #(1)::n_t #(3)::K)) b = new;
  c_t #(k_t #(q_t #(2)::n_t #(3)::K)) c = new;
  c_t #(o_t #(1)::q3_t) d = new;
  c_t #(o_t #(1)::q3_t) e = new;
  c_t #(o_t #(2)::q3_t) f = new;
  c_t #(o_t #(1)::n_t) g = new;
  c_t #(o_t #(1)::n_t) h = new;
  c_t #(o_t #(2)::n_t) i = new;
  c_t #(o_t #(1)::v7_t) j = new;
  c_t #(o_t #(2)::v7_t) k = new;
  c_t #(k_t #(7)) l = new;
  initial begin
    a.s = b.s;
    d.s = e.s;
    d.s = a.s;
    f.s = c.s;
    g.s = h.s;
    j.s = k.s;
    j.s = l.s;
  end
endmodule
)",
                           {});
}

TEST(ParameterizedDataTypeElaboration, ATypedefThroughAClassTakesItsArguments) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { T a; } s_t;
endclass
class k_t #(int N = 1);
  typedef struct { int a; } s_t;
endclass
class d_t #(type T = int, int N = 1);
  typedef c_t #(T)::s_t v_t;
  typedef k_t #(N)::s_t w_t;
  typedef c_t #(c_t #(T))::s_t x_t;
  typedef c_t #(type(T))::s_t y_t;
endclass
module t;
  d_t #(byte, 2)::v_t v;
  d_t #(byte, 2)::w_t w;
  d_t #(byte, 2)::x_t x;
  d_t #(byte, 2)::y_t y;
  c_t #(byte)::s_t vb;
  c_t #(int)::s_t vi;
  k_t #(2)::s_t w2;
  k_t #(1)::s_t w1;
  c_t #(c_t #(byte))::s_t xb;
  c_t #(c_t #(int))::s_t xi;
  initial begin
    v = vb;
    w = w2;
    x = xb;
    y = vb;
    v = vi;
    w = w1;
    x = xi;
    y = vi;
  end
endmodule
)",
                           {29, 30, 31, 32});
}

TEST(ParameterizedDataTypeElaboration,
     DISABLED_AnInheritedDefaultReadsTheBasesValue) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class k_t #(int N = 1);
endclass
class o_t #(int N = 1, type U = k_t #(N));
endclass
class e_t #(int M = 1) extends o_t #(M);
  typedef c_t #(U) w_t;
endclass
module t;
  e_t #(1)::w_t x = new;
  e_t #(2)::w_t y = new;
  initial x.s = y.s;
endmodule
)",
                           {15});
}

TEST(ParameterizedDataTypeElaboration, ATypedefGivenANumberKeepsIt) {
  ExpectUnlikeStructuresAt(R"(class k_t #(int N = 1);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class o_t #(int N = 1);
  localparam int M = 3;
  typedef k_t #(7) v_t;
endclass
module t;
  o_t #(2)::v_t x = new;
  k_t #(7) y = new;
  k_t #(3) z = new;
  initial begin
    x.s = y.s;
    x.s = z.s;
  end
endmodule
)",
                           {15});
}

}  // namespace
