#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_unlike_structures.h"

namespace {

TEST(TypeParameterMembers, AreThoseOfEachSpecializationsStructure) {
  const std::string kClass =
      "module t;\n"
      "  typedef struct { int k; } has_t;\n"
      "  typedef struct { int j; } lacks_t;\n"
      "  class K #(type T = has_t);\n"
      "    function int of(T y); return y.k; endfunction\n"
      "  endclass\n"
      "  K #(has_t) a;\n";
  ElabFixture has;
  ElaborateSrc(kClass + "  lacks_t b;\nendmodule\n", has);
  EXPECT_EQ(has.diag.ErrorCount(), 0u);
  ElabFixture lacks;
  ElaborateSrc(kClass + "  K #(lacks_t) b;\nendmodule\n", lacks);
  EXPECT_TRUE(ReportedError(lacks.diag.Diagnostics(),
                            "structure 'T' has no member named 'k'", 5,
                            "23.7"));
  EXPECT_EQ(lacks.diag.ErrorCount(), 1u);
}

TEST(NestedSpecializationElaboration,
     AMemberOfItsClasssTypeParameterIsJudgedAtEveryDepth) {
  ExpectUnlikeStructuresAt(R"(typedef struct { int a; } u_t;
typedef struct { int a; } w_t;
class c_t #(type P = int, type S = u_t);
  S v;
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
module t;
  c_t #(n14_t, w_t) g = new;
  c_t #(c_t #(n14_t), w_t) h = new;
  c_t #(c_t #(c_t #(n14_t)), w_t) k = new;
  u_t u;
  w_t w;
  initial begin
    g.v = w;
    h.v = w;
    k.v = w;
    g.v = u;
    h.v = u;
    k.v = u;
  end
endmodule
)",
                           {30, 31, 32});
}

TEST(NestedSpecializationElaboration,
     AMemberOfTheModulesTypeParameterIsJudged) {
  ExpectUnlikeStructuresAt(R"(typedef struct { int a; } u_t;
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
  m i ();
endmodule
)",
                           {28});
}

TEST(NestedSpecializationElaboration, TheInnermostTypeTellsThemApart) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type P = int);
  typedef struct { int a; } s_t;
  s_t s;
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
typedef c_t #(n16_t) n17_t;
typedef c_t #(byte) b1_t;
typedef c_t #(b1_t) b2_t;
typedef c_t #(b2_t) b3_t;
typedef c_t #(b3_t) b4_t;
typedef c_t #(b4_t) b5_t;
typedef c_t #(b5_t) b6_t;
typedef c_t #(b6_t) b7_t;
typedef c_t #(b7_t) b8_t;
typedef c_t #(b8_t) b9_t;
typedef c_t #(b9_t) b10_t;
typedef c_t #(b10_t) b11_t;
typedef c_t #(b11_t) b12_t;
typedef c_t #(b12_t) b13_t;
typedef c_t #(b13_t) b14_t;
typedef c_t #(b14_t) b15_t;
typedef c_t #(b15_t) b16_t;
typedef c_t #(b16_t) b17_t;
typedef c_t #(int) m1_t;
typedef c_t #(m1_t) m2_t;
typedef c_t #(m2_t) m3_t;
typedef c_t #(m3_t) m4_t;
typedef c_t #(m4_t) m5_t;
typedef c_t #(m5_t) m6_t;
typedef c_t #(m6_t) m7_t;
typedef c_t #(m7_t) m8_t;
typedef c_t #(m8_t) m9_t;
typedef c_t #(m9_t) m10_t;
typedef c_t #(m10_t) m11_t;
typedef c_t #(m11_t) m12_t;
typedef c_t #(m12_t) m13_t;
typedef c_t #(m13_t) m14_t;
typedef c_t #(m14_t) m15_t;
typedef c_t #(m15_t) m16_t;
typedef c_t #(m16_t) m17_t;
module t;
  n15_t x15 = new;
  b15_t y15 = new;
  n16_t x16 = new;
  b16_t y16 = new;
  n17_t x = new;
  b17_t y = new;
  m17_t z = new;
  initial begin
    x.s = z.s;
    x15.s = y15.s;
    x16.s = y16.s;
    x.s = y.s;
  end
endmodule
)",
                           {66, 67, 68});
}

TEST(NestedSpecializationElaboration,
     AClassThatNamesALargerSpecializationOfItselfIsJudged) {
  ExpectUnlikeStructuresAt(R"(typedef struct { int a; } u_t;
typedef struct { int a; } w_t;
class c_t #(type P = int, type S = u_t);
  S v;
  c_t #(c_t #(P), S) n;
endclass
module t;
  c_t #(int, w_t) h = new;
  u_t u;
  w_t w;
  initial begin
    h.v = w;
    h.v = u;
    if (h.n != null) begin
      h.n.v = w;
      h.n.v = u;
      h.n.n.n.n.n.n.n.n.n.n.n.n.n.n.n.n.n.n.v = w;
      h.n.n.n.n.n.n.n.n.n.n.n.n.n.n.n.n.n.n.v = u;
    end
  end
endmodule
)",
                           {13, 16, 18});
}

TEST(NestedSpecializationElaboration, AnOverrideOfItsMethodIsJudged) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct { int a; } u_t;
typedef struct { int a; } w_t;
class c_t #(type P = int, type S = u_t);
  virtual function void f(S a);
  endfunction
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
class d_t extends c_t #(n16_t, w_t);
  virtual function void f(w_t a);
  endfunction
endclass
class e_t extends c_t #(n16_t, w_t);
  virtual function void f(u_t a);
  endfunction
endclass
module t;
  d_t d = new;
  e_t e = new;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "virtual method override argument 'a' has mismatched type", 28, "8.20"));
}

TEST(HandedOnArgumentElaboration, AnArgumentKeepsItsValueThroughTwoClasses) {
  ExpectUnlikeStructuresAt(R"(interface a_if #(int W = 1);
  logic [W-1:0] v;
endinterface
class k_t #(int N = 0);
endclass
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class h_t #(type T = int);
  c_t #(T) c = new;
endclass
class o_t #(int N = 0);
  h_t #(k_t #(N)) h = new;
endclass
module t;
  h_t #(k_t #(1)) x = new;
  h_t #(k_t #(1)) y = new;
  h_t #(k_t #(2)) z = new;
  h_t #(mailbox #(int)) m = new;
  h_t #(mailbox #(int)) n = new;
  h_t #(mailbox #(byte)) o = new;
  h_t #(virtual a_if #(4)) p = new;
  h_t #(virtual a_if #(4)) q = new;
  h_t #(virtual a_if #(8)) r = new;
  o_t #(1) f = new;
  o_t #(2) g = new;
  initial begin
    x.c.s = y.c.s;
    m.c.s = n.c.s;
    p.c.s = q.c.s;
    x.c.s = f.h.c.s;
    x.c.s = z.c.s;
    m.c.s = o.c.s;
    p.c.s = r.c.s;
    x.c.s = g.h.c.s;
    f.h.c.s = g.h.c.s;
  end
endmodule
)",
                           {33, 34, 35, 36, 37});
}

TEST(HandedOnArgumentElaboration, AnArgumentIsReadWhereItIsWritten) {
  ExpectUnlikeStructuresAt(R"(package p;
  parameter int M = 1;
  class k_t #(int N = 0);
  endclass
endpackage
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
  static function int f();
    return 1;
  endfunction
endclass
class h_t #(type T = int);
  c_t #(T) c = new;
  static function int f();
    return 1;
  endfunction
endclass
class u_t;
  parameter int M = 2;
  rand int a[2];
  h_t #(p::k_t #(M)) h = new;
  h_t #(p::k_t #(p::M)) g = new;
  constraint q { foreach (a[i]) a[i] == h_t #(p::k_t #(M))::f(); }
endclass
class v_t;
  parameter int M = 2;
  h_t #(p::k_t #(M)) h = new;
endclass
class w_t #(int M = 2);
  h_t #(p::k_t #(M)) h = new;
  h_t #(p::k_t #(.N(M))) g = new;
endclass
module t;
  import p::*;
  u_t u = new;
  v_t v = new;
  w_t #(1) w = new;
  w_t #(2) x = new;
  h_t #(k_t #(M)) a = new;
  h_t #(k_t #(M + 1)) b = new;
  h_t #(mailbox #(k_t #(M))) m = new;
  h_t #(mailbox #(k_t #(M + 1))) n = new;
  initial begin
    u.h.c.s = v.h.c.s;
    u.h.c.s = x.h.c.s;
    u.h.c.s = b.c.s;
    u.g.c.s = a.c.s;
    w.h.c.s = a.c.s;
    w.h.c.s = w.g.c.s;
    u.h.c.s = u.g.c.s;
    u.h.c.s = a.c.s;
    w.h.c.s = x.h.c.s;
    v.h.c.s = w.h.c.s;
    a.c.s = b.c.s;
    m.c.s = n.c.s;
  end
endmodule
)",
                           {51, 52, 53, 54, 55, 56});
}

TEST(HandedOnArgumentElaboration, APackagesConstantIsTheArgumentsValue) {
  ExpectUnlikeStructuresAt(R"(package p;
  parameter int M = 1;
  class k_t #(int N = 0);
  endclass
endpackage
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  c_t #(p::k_t #(p::M)) x = new;
  c_t #(p::k_t #(1)) y = new;
  c_t #(p::k_t #(2)) z = new;
  initial begin
    x.s = y.s;
    x.s = z.s;
  end
endmodule
)",
                           {16});
}

TEST(HandedOnArgumentElaboration, TheUnitsConstantIsTheArgumentsValue) {
  ExpectUnlikeStructuresAt(R"(parameter int Q = 1;
package p;
  class k_t #(int N = 0);
  endclass
endpackage
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  parameter int Q = 2;
  c_t #(p::k_t #($unit::Q)) x = new;
  c_t #(p::k_t #(1)) y = new;
  c_t #(p::k_t #(2)) z = new;
  initial begin
    x.s = y.s;
    x.s = z.s;
  end
endmodule
)",
                           {17});
}

TEST(TypesByTheirArguments, OneWithAnArgumentThatIsNoConstantIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  class C #(int N = 1);
  endclass
  int v;
  C #(v) a;
  C #(2) b;
  initial $display("%b", type(a) == type(b));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'C' parameter override is not a constant exp"
                            "ression",
                            5, "23.10.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(TypesByTheirArguments,
     ASecondOneWithAnArgumentThatIsNoConstantIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  class C #(int N = 1);
  endclass
  int v;
  C #(v) a;
  C #(2) b;
  initial $display("%b", type(b) == type(a));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'C' parameter override is not a constant exp"
                            "ression",
                            5, "23.10.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
