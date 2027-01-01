#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_unlike_structures.h"

namespace {

TEST(TypeOperatorOperandElaboration,
     ArraysAndStructuresGiveTheirElementsTypes) {
  ExpectUnlikeStructuresAt(R"(typedef logic [11:0] w_t;
typedef struct packed signed { logic [3:0] a; logic [3:0] b; } ps_t;
typedef ps_t [1:0] pp_t;
typedef struct { int i; logic [4:0] v; byte y [3]; } us_t;
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  int i;
  int d [];
  int q [$];
  int m [string];
  int g [2][3];
  logic [7:0] k;
  byte b;
  ps_t ps;
  pp_t pp;
  us_t us;
  c_t #(type(d.size() + i)) a1 = new;
  c_t #(type(q.size() + i)) a2 = new;
  c_t #(type(m.num() + i)) a3 = new;
  c_t #(type(g[0].sum() + i)) a4 = new;
  c_t #(type(ps + ps)) b1 = new;
  c_t #(type(pp + pp)) b2 = new;
  c_t #(type(us.v + us.v)) b3 = new;
  c_t #(type(us.y[0] + b)) b4 = new;
  c_t #(type(w_t'(i))) e1 = new;
  c_t #(type({k, k}[4:2])) e2 = new;
  c_t #(type($signed(k))) e3 = new;
  c_t #(int) x1 = new;
  c_t #(logic signed [7:0]) x2 = new;
  c_t #(logic [4:0]) x4 = new;
  c_t #(byte) x5 = new;
  c_t #(w_t) x6 = new;
  initial begin
    a1.s = x1.s;
    a2.s = x1.s;
    a3.s = x1.s;
    a4.s = x1.s;
    b3.s = x4.s;
    b4.s = x5.s;
    e1.s = x6.s;
    e3.s = x2.s;
    a1.s = x5.s;
    a2.s = x5.s;
    a3.s = x5.s;
    a4.s = x5.s;
    b1.s = x6.s;
    b2.s = x2.s;
    b3.s = x6.s;
    b4.s = x1.s;
    e1.s = x4.s;
    e2.s = x4.s;
    e3.s = x5.s;
  end
endmodule
)",
                           {45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55});
}

TEST(TypeOperatorOperandElaboration, ASizeCastHasTheSizeItNames) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  parameter int P = 5;
  logic [7:0] u;
  bit signed [7:0] v;
  c_t #(type(5'(u))) a = new;
  c_t #(type(P'(u))) b = new;
  c_t #(type((P + 1)'(u))) c = new;
  c_t #(type(5'(v))) d = new;
  c_t #(logic [4:0]) w = new;
  c_t #(logic [5:0]) x = new;
  c_t #(bit signed [4:0]) y = new;
  initial begin
    a.s = w.s;
    b.s = w.s;
    c.s = x.s;
    d.s = y.s;
    a.s = x.s;
    b.s = x.s;
    c.s = w.s;
    d.s = w.s;
  end
endmodule
)",
                           {21, 22, 23, 24});
}

TEST(TypeOperatorOperandElaboration, AnEnumerationGivesItsBaseType) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  typedef enum { C, D } n_t;
  typedef logic [2:0] b_t;
  typedef enum b_t { E, F } m_t;
  typedef enum bit [3:0] { G, H } o_t;
  typedef o_t [1:0] p_t;
  n_t n;
  m_t m;
  o_t o;
  p_t p;
  int i;
  c_t #(type(n + n)) a = new;
  c_t #(type(-n)) b = new;
  c_t #(type(n + i)) c = new;
  c_t #(type(m | m)) d = new;
  c_t #(type(o | o)) e = new;
  c_t #(type(p | p)) f = new;
  c_t #(int) u = new;
  c_t #(int unsigned) v = new;
  c_t #(logic [2:0]) w = new;
  c_t #(bit [3:0]) x = new;
  initial begin
    a.s = u.s;
    b.s = u.s;
    c.s = u.s;
    d.s = w.s;
    e.s = x.s;
    a.s = v.s;
    b.s = v.s;
    c.s = v.s;
    d.s = x.s;
    e.s = w.s;
    f.s = x.s;
  end
endmodule
)",
                           {32, 33, 34, 35, 36, 37});
}

TEST(TypeOperatorOperandElaboration, AnEnumerationIsBasedOnAnExpressionsType) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class g_t #(type P = logic [7:0]);
  static P k;
  localparam type B = type(k + k);
  typedef enum B { G, H } e_t;
  static e_t e;
  c_t #(type(e | e)) x = new;
  c_t #(type(e | e)) y = new;
  c_t #(logic [3:0]) z = new;
endclass
module t;
  g_t #(logic [5:0]) g = new;
  initial begin
    g.x.s = g.y.s;
    g.x.s = g.z.s;
  end
endmodule
)",
                           {18});
}

std::string ChainOfTypes(std::string_view lifetime, int steps,
                         std::string_view second_operand) {
  std::string chain = std::format("  {}P v0;\n", lifetime);
  for (int i = 1; i <= steps; ++i) {
    chain += std::format(
        "  typedef type(v{0} + {2}) t{1}_t;\n  {3}t{1}_t v{1};\n", i - 1, i,
        second_operand.empty() ? std::format("v{}", i - 1)
                               : std::string(second_operand),
        lifetime);
  }
  return chain + std::format(
                     "  c_t #(t{0}_t) x = new;\n"
                     "  c_t #(t{0}_t) y = new;\n"
                     "  c_t #(logic [7:0]) z = new;\n",
                     steps);
}

std::string ModuleOfChainedTypes(std::string_view name, int steps,
                                 std::string_view second_operand) {
  return std::format(
      "module {};\n"
      "  parameter type P = logic [7:0];\n"
      "{}"
      "  initial begin\n"
      "    x.s = y.s;\n"
      "    x.s = z.s;\n"
      "  end\n"
      "endmodule\n",
      name, ChainOfTypes("", steps, second_operand));
}

std::string ClassOfChainedTypes(std::string_view name, int steps,
                                std::string_view second_operand) {
  return std::format(
      "class {} #(type P = logic [7:0]);\n"
      "{}"
      "endclass\n",
      name, ChainOfTypes("static ", steps, second_operand));
}

TEST(TypeOperatorOperandElaboration, TypesThatBuildOnEachOtherAreAllFollowed) {
  ExpectUnlikeStructuresAt(
      "class c_t #(type T = int);\n"
      "  typedef struct { int a; } s_t;\n"
      "  s_t s;\n"
      "endclass\n" +
          ModuleOfChainedTypes("m", 70, "1'b1") +
          ModuleOfChainedTypes("n", 40, "") +
          "module t;\n"
          "  m #(.P(logic [5:0])) i();\n"
          "  n #(.P(logic [5:0])) j();\n"
          "endmodule\n",
      {153, 244});
}

TEST(TypeOperatorOperandElaboration,
     TypesOfAClassThatBuildOnEachOtherAreAllFollowed) {
  ExpectUnlikeStructuresAt(
      "class c_t #(type T = int);\n"
      "  typedef struct { int a; } s_t;\n"
      "  s_t s;\n"
      "endclass\n" +
          ClassOfChainedTypes("m_t", 70, "1'b1") +
          ClassOfChainedTypes("n_t", 40, "") +
          "module t;\n"
          "  m_t #(logic [5:0]) i = new;\n"
          "  n_t #(logic [5:0]) j = new;\n"
          "  initial begin\n"
          "    i.x.s = i.y.s;\n"
          "    j.x.s = j.y.s;\n"
          "    i.x.s = i.z.s;\n"
          "    j.x.s = j.z.s;\n"
          "  end\n"
          "endmodule\n",
      {243, 244});
}

TEST(TypeOperatorOperandElaboration, ATypeThatLeadsBackToItselfEnds) {
  ElabFixture f;
  ElaborateSrc(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module m;
  parameter type P = logic [7:0];
  P k;
  typedef type(w + k) w_t;
  w_t w;
  c_t #(type(w)) x = new;
  c_t #(type(w)) y = new;
  initial x.s = y.s;
endmodule
module t;
  m #(.P(logic [5:0])) i();
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "declaration of type 'w_t' does not precede this reference to it", 8,
      "6.18"));
}

TEST(TypeOperatorOperandElaboration, AWithClausesExpressionGivesTheType) {
  ExpectUnlikeStructuresAt(R"(package p;
  logic [6:0] x;
endpackage
typedef struct { logic [6:0] v; } u_t;
typedef int a_t [3];
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  u_t us [3];
  logic [3:0] r [3];
  byte g [2][3];
  function automatic a_t ints();
    return '{1, 2, 3};
  endfunction
  function automatic logic [8:0] wide(int n);
    return 9'(n);
  endfunction
  c_t #(type(r.sum with (item + g[0][1]))) a2 = new;
  c_t #(type(r.sum with (item + wide(1)))) a3 = new;
  c_t #(type(r.sum with (item + us[0].v))) a4 = new;
  c_t #(type(r.sum with (item + p::x))) a5 = new;
  c_t #(type(r.sum with (item.index))) a6 = new;
  c_t #(type(ints().sum())) a7 = new;
  c_t #(type(g.sum with (item.sum()))) a8 = new;
  c_t #(logic [6:0]) x1 = new;
  c_t #(logic [7:0]) x2 = new;
  c_t #(logic [8:0]) x3 = new;
  c_t #(int) x4 = new;
  c_t #(byte) x5 = new;
  initial begin
    a2.s = x2.s;
    a3.s = x3.s;
    a4.s = x1.s;
    a5.s = x1.s;
    a6.s = x4.s;
    a7.s = x4.s;
    a8.s = x5.s;
    a2.s = x1.s;
    a3.s = x1.s;
    a4.s = x2.s;
    a5.s = x2.s;
    a6.s = x5.s;
    a7.s = x5.s;
    a8.s = x4.s;
  end
endmodule
)",
                           {40, 41, 42, 43, 44, 45, 46});
}

TEST(TypeOperatorOperandElaboration, ALetInstanceOfItsBodysTypeIsAccepted) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  logic [7:0] k;
  let twice(a) = a + a;
  c_t #(type(twice(k))) x = new;
  c_t #(type(twice(k) + k)) y = new;
  c_t #(logic [7:0]) z = new;
  c_t #(logic [3:0]) n = new;
  initial begin
    x.s = z.s;
    y.s = z.s;
  end
endmodule
)",
                           {});
}

TEST(TypeOperatorOperandElaboration,
     DISABLED_ALetInstanceIsToldFromAnotherType) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  logic [7:0] k;
  let twice(a) = a + a;
  c_t #(type(twice(k))) x = new;
  c_t #(type(twice(k) + k)) y = new;
  c_t #(logic [7:0]) z = new;
  c_t #(logic [3:0]) n = new;
  initial begin
    x.s = n.s;
    y.s = n.s;
  end
endmodule
)",
                           {13, 14});
}

TEST(TypeOperatorOperandElaboration,
     AnOperandOfAnUndeclaredPackageIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  logic [7:0] k;
  c_t #(type(gone::x + k)) x = new;
  c_t #(int) y = new;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to unresolved package or scope 'gone'",
                            7, "26.3"));
}

TEST(TypeOperatorOperandElaboration, AnOperandOfUnknownShapeIsNotJudged) {
  ExpectUnlikeStructuresAt(
      R"(typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
typedef struct { int i; byte z [$bits(p_t)]; } zs_t;
typedef int ia_t [4];
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  zs_t zs;
  bit b;
  logic [127:0] w;
  int i;
  c_t #(type(b ? zs : zs)) a1 = new;
  c_t #(type(b ? zs : zs)) b1 = new;
  c_t #(type(ia_t'(w).sum() + i)) a2 = new;
  c_t #(int) b2 = new;
  initial begin
    a1.s = b1.s;
    a2.s = b2.s;
  end
endmodule
)",
      {});
}

TEST(TypeOperatorOperandElaboration, AnOperandMayStartAtAnExpression) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  logic [7:0] k;
  int i;
  c_t #(type({k, k}[2])) a1 = new;
  c_t #(type(string'("ab").len() + i)) a2 = new;
  c_t #(logic) b1 = new;
  c_t #(int) b2 = new;
  c_t #(logic [7:0]) n1 = new;
  c_t #(byte) n2 = new;
  initial begin
    a1.s = b1.s;
    a2.s = b2.s;
    a1.s = n1.s;
    a2.s = n2.s;
  end
endmodule
)",
                           {17, 18});
}

TEST(TypeOperatorOperandElaboration, ACastToANamedTypeHasThatType) {
  ExpectUnlikeStructuresAt(R"(typedef logic [11:0] w_t;
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  logic [3:0] k;
  int i;
  c_t #(type(w_t'(i) + k)) x = new;
  c_t #(w_t) y = new;
  c_t #(int) z = new;
  initial begin
    x.s = y.s;
    x.s = z.s;
  end
endmodule
)",
                           {14});
}

TEST(TypeOperatorOperandElaboration, AnIndexLocatorGivesAQueueOfTheIndexType) {
  ExpectUnlikeStructuresAt(R"(typedef int i3_t [3];
typedef int iq_t [$];
typedef byte bq_t [$];
typedef string sq_t [$];
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  int a [3];
  int q [$];
  int m [string];
  c_t #(type(a.find_index with (item > 0))) x1 = new;
  c_t #(type(a.find_first_index with (item > 0))) x2 = new;
  c_t #(type(a.find_last_index with (item > 0))) x3 = new;
  c_t #(type(q.unique_index())) x4 = new;
  c_t #(type(m.unique_index())) x5 = new;
  c_t #(iq_t) y = new;
  c_t #(sq_t) w = new;
  c_t #(bq_t) n = new;
  c_t #(i3_t) f = new;
  initial begin
    x1.s = y.s;
    x2.s = y.s;
    x3.s = y.s;
    x4.s = y.s;
    x5.s = w.s;
    x1.s = n.s;
    x2.s = f.s;
    x3.s = n.s;
    x4.s = f.s;
    x5.s = y.s;
  end
endmodule
)",
                           {28, 29, 30, 31, 32});
}

TEST(TypeOperatorOperandElaboration,
     AnIndexLocatorThatReadsNoElementGivesTheSameQueue) {
  ExpectUnlikeStructuresAt(R"(typedef int i3_t [3];
typedef int iq_t [$];
typedef byte bq_t [$];
typedef string sq_t [$];
class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  int a [3];
  int q [$];
  int m [string];
  c_t #(type(a.unique_index())) x1 = new;
  c_t #(type(q.find_index with (1))) x2 = new;
  c_t #(type(q.find_first_index with (1))) x3 = new;
  c_t #(type(q.find_last_index with (1))) x4 = new;
  c_t #(type(m.find_index with (1))) x5 = new;
  c_t #(iq_t) y = new;
  c_t #(sq_t) w = new;
  c_t #(bq_t) n = new;
  c_t #(i3_t) f = new;
  initial begin
    x1.s = y.s;
    x2.s = y.s;
    x3.s = y.s;
    x4.s = y.s;
    x5.s = w.s;
    x1.s = n.s;
    x2.s = f.s;
    x3.s = n.s;
    x4.s = f.s;
    x5.s = y.s;
  end
endmodule
)",
                           {28, 29, 30, 31, 32});
}

TEST(TypeOperatorOperandElaboration, SelfGivesAProcess) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  c_t #(type(process::self())) x = new;
  c_t #(process) y = new;
  c_t #(semaphore) z = new;
  initial begin
    x.s = y.s;
    x.s = z.s;
  end
endmodule
)",
                           {11});
}

TEST(TypeOperatorOperandElaboration, ADesignsOwnProcessClassHasItsOwnSelf) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
class process;
  static function byte self();
    return 1;
  endfunction
endclass
module t;
  c_t #(type(process::self())) x = new;
  c_t #(type(std::process::self())) w = new;
  c_t #(byte) y = new;
  c_t #(std::process) v = new;
  c_t #(process) z = new;
  initial begin
    x.s = y.s;
    w.s = v.s;
    x.s = z.s;
    w.s = z.s;
  end
endmodule
)",
                           {19, 20});
}

TEST(TypeOperatorOperandElaboration, NewIsNoOperandInAnArgument) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  c_t #(type(new)) x;
endmodule
)",
                                  f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'new' is not an expression and cannot be the "
                            "operand of the type operator",
                            6, "A.8.4"));
}

TEST(TypeOperatorOperandElaboration, AProcessStateAddedToAnIntIsAccepted) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  int i;
  c_t #(type(i + process::RUNNING)) x = new;
  c_t #(int) y = new;
  initial x.s = y.s;
endmodule
)",
                           {});
}

TEST(TypeOperatorOperandElaboration,
     DISABLED_AProcessStateAddedToAnIntIsNoByte) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  int i;
  c_t #(type(i + process::RUNNING)) x = new;
  c_t #(byte) y = new;
  initial x.s = y.s;
endmodule
)",
                           {9});
}

TEST(TypeOperatorOperandElaboration, ACastToATypeAsWideAsAnotherIsAccepted) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module t;
  logic [7:0] k;
  typedef logic [$size(k)-1:0] w_t;
  c_t #(type(w_t'(k) + k)) x = new;
  c_t #(logic [7:0]) y = new;
  initial x.s = y.s;
endmodule
)",
                           {});
}

}  // namespace
