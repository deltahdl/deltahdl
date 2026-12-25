#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "parser/ast_expr.h"
#include "simulator/operand_type.h"

using namespace delta;

namespace {

constexpr std::string_view kOtherPackage =
    "package pk;\n"
    "  class X #(type T = int);\n"
    "    T v;\n"
    "    function int w(); return $bits(v); endfunction\n"
    "  endclass\n"
    "endpackage\n";

constexpr std::string_view kClasses =
    "class X #(type T = int);\n"
    "  T v;\n"
    "  function int w(); return $bits(v); endfunction\n"
    "endclass\n"
    "class Z #(int W = 1, type T = int);\n"
    "  T v;\n"
    "  function int w(); return $bits(v) * 10 + W; endfunction\n"
    "endclass\n"
    "localparam int N = 5;\n";

struct DeclaringScope {
  std::string_view open;
  std::string_view close;
  std::string_view import;
  std::string_view name;
};

constexpr DeclaringScope kDeclaringScopes[] = {
    {"package q;\n", "endpackage\n", "", "q::"},
    {"package q;\n", "endpackage\n", "import q::*;\n", ""},
    {"", "", "", ""},
};

std::string Named(std::string_view text, std::string_view name) {
  std::string named(text);
  for (std::size_t at = named.find('@'); at != std::string::npos;
       at = named.find('@')) {
    named.replace(at, 1, name);
  }
  return named;
}

void ExpectPrinted(std::string_view variables, std::string_view use,
                   std::string_view printed) {
  for (const DeclaringScope& scope : kDeclaringScopes) {
    const std::string kSource = std::string(kOtherPackage)
                                    .append(scope.open)
                                    .append(kClasses)
                                    .append(variables)
                                    .append(scope.close)
                                    .append("module top;\n")
                                    .append(scope.import)
                                    .append(Named(use, scope.name))
                                    .append("endmodule\n");
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), printed);
  }
}

TEST(ScopeVariableNewSim, InitializerConstructsTheSpecialization) {
  ExpectPrinted(
      "X #(logic [6:0]) a = new;\n"
      "Z #(3, logic [1:0]) b = new;\n"
      "Z #(.T(logic [1:0]), .W(4)) c = new;\n"
      "X #(logic [N-1:0]) d = new;\n"
      "pk::X #(logic [6:0]) e = new;\n"
      "X g = new;\n",
      "initial begin\n"
      "  $display(\"%0d %0d %0d\", @a.w(), $bits(@a.v), @b.w());\n"
      "  $display(\"%0d %0d %0d %0d\", @c.w(), @d.w(), @e.w(), @g.w());\n"
      "end\n",
      "7 7 23\n24 5 7 32\n");
}

TEST(ScopeVariableNewSim, ProcedureConstructsTheSpecialization) {
  ExpectPrinted(
      "X #(logic [6:0]) a;\n"
      "Z #(3, logic [1:0]) b;\n"
      "Z #(.T(logic [1:0]), .W(4)) c;\n"
      "X #(logic [N-1:0]) d;\n"
      "pk::X #(logic [6:0]) e;\n"
      "X g;\n",
      "initial begin\n"
      "  @a = new;\n"
      "  @b = new;\n"
      "  @c = new;\n"
      "  @d = new;\n"
      "  @e = new;\n"
      "  @g = new;\n"
      "  $display(\"%0d %0d %0d\", @a.w(), $bits(@a.v), @b.w());\n"
      "  $display(\"%0d %0d %0d %0d\", @c.w(), @d.w(), @e.w(), @g.w());\n"
      "end\n",
      "7 7 23\n24 5 7 32\n");
}

TEST(ClassConstructorSim, AnAssociativePropertyTakesItsInitializerFirst) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int smap_t [string];\n"
          "  typedef int si_t [string];\n"
          "  class B;\n"
          "    int bp [string] = '{\"b\": 7};\n"
          "  endclass\n"
          "  class C extends B;\n"
          "    int p [string] = '{\"a\": 1, \"b\": 2};\n"
          "    int pi [int] = '{3: 30, 4: 40};\n"
          "    int pw [*] = '{5: 50};\n"
          "    smap_t pt = '{\"a\": 1};\n"
          "    smap_t py = smap_t'{\"c\": 3};\n"
          "    int pq [string][$] = '{\"a\": '{1, 2}};\n"
          "    int pf [string][2] = '{\"a\": '{3, 4}};\n"
          "    int af [int][2] = '{3: '{1, 2}};\n"
          "    int ai [int][string] = '{1: '{\"k\": 4}, default: si_t'{\"z\": "
          "9}};\n"
          "    static int sp [string] = '{\"s\": 5};\n"
          "    function new(); p[\"c\"] = 3; endfunction\n"
          "  endclass\n"
          "  class D extends C;\n"
          "    int dp [int] = '{1: 11};\n"
          "  endclass\n"
          "  C h, g;\n"
          "  D d;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d\", C::sp.num(), C::sp[\"s\"]);\n"
          "    h = new; d = new;\n"
          "    $display(\"%0d %0d %0d %0d\", h.p.num(), h.p[\"a\"], "
          "h.p[\"b\"], h.p[\"c\"]);\n"
          "    $display(\"%0d %0d %0d %0d\", h.pi.num(), h.pi[4], h.pw.num(), "
          "h.pw[5]);\n"
          "    $display(\"%0d %0d %0d %0d\", h.pt.num(), h.pt[\"a\"], "
          "h.py.num(), h.py[\"c\"]);\n"
          "    $display(\"%0d %0d %0d %0d\", h.pq[\"a\"].size(), "
          "h.pq[\"a\"][1], h.pf[\"a\"][1], h.af[3][1]);\n"
          "    $display(\"%0d %0d %0d %0d\", h.ai.num(), h.ai[1][\"k\"], "
          "h.ai[6][\"z\"], h.ai[1].num());\n"
          "    $display(\"%0d %0d %0d %0d %0d\", d.dp[1], d.p[\"b\"], "
          "d.bp[\"b\"], h.bp.num(), h.sp[\"s\"]);\n"
          "    h.p[\"a\"] = 99; g = new;\n"
          "    $display(\"%0d %0d %0d\", g.p[\"a\"], g.p.num(), h.p[\"a\"]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 5\n3 1 2 3\n2 40 1 50\n1 1 1 3\n2 2 4 2\n1 4 9 1\n11 2 7 1 5\n"
      "1 3 99\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ClassConstructorSim, AQueuePropertyOfArraysTakesItsInitializer) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef int a_t [2];\n"
                       "class K;\n"
                       "  int qi [$][2] = '{'{4, 5}, '{6, 7}};\n"
                       "  static int sq [$][2] = '{'{8, 9}};\n"
                       "  a_t tq [$] = '{'{1, 2}, '{3, 4}};\n"
                       "  int dd [][2] = '{'{3, 4}, '{5, 6}};\n"
                       "  int qq [$][$] = '{'{1}, '{2, 3}};\n"
                       "endclass\n"
                       "class D extends K; endclass\n"
                       "module t;\n"
                       "  K k = new;\n"
                       "  D d = new;\n"
                       "  int r [2];\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d\", k.qi.size(), k.qi[0][1], "
                       "k.qi[1][0]);\n"
                       "    $display(\"%0d %0d %0d\", K::sq.size(), "
                       "K::sq[0][0], K::sq[0][1]);\n"
                       "    $display(\"%0d %0d %0d\", k.tq.size(), k.tq[0][1], "
                       "k.tq[1][0]);\n"
                       "    $display(\"%0d %0d %0d\", k.dd.size(), k.dd[0][1], "
                       "k.dd[1][0]);\n"
                       "    $display(\"%0d %0d %0d\", k.qq.size(), "
                       "k.qq[1].size(), k.qq[1][1]);\n"
                       "    $display(\"%0d %0d\", d.qi[1][1], d.tq[0][0]);\n"
                       "    r = k.qi.pop_back();\n"
                       "    $display(\"%0d %0d %0d\", r[0], r[1], "
                       "k.qi.size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 5 6\n1 8 9\n2 2 3\n2 4 5\n2 2 3\n7 1\n6 7 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassConstructorSim, SuperNewReadsNoLocalOfTheCodeThatCalledNew) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class B;\n"
                 "  int v;\n"
                 "  function new(int a); v = a; endfunction\n"
                 "endclass\n"
                 "class D extends B;\n"
                 "  static int x = 3;\n"
                 "  function new(); super.new(x); endfunction\n"
                 "endclass\n"
                 "class E extends B(7 + D::x);\n"
                 "endclass\n"
                 "module t;\n"
                 "  int y = 4;\n"
                 "  class F extends B(y); endclass\n"
                 "  initial begin\n"
                 "    automatic int x = 50, y = 60;\n"
                 "    automatic D d = new;\n"
                 "    automatic E e = new;\n"
                 "    automatic F g = new;\n"
                 "    $display(\"%0d %0d %0d %0d\", d.v, e.v, g.v, x + y);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3 10 4 110\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassConstructorSim, ArgumentsPassedOnByDefaultAreReadWhereNewIsCalled) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B;\n"
          "  int v;\n"
          "  function new(int a, output int o); v = a; o = a + 1; endfunction\n"
          "endclass\n"
          "class D extends B(default);\n"
          "  int k;\n"
          "  function new(int k, default); this.k = k; endfunction\n"
          "endclass\n"
          "class U;\n"
          "  int p = 6;\n"
          "  int q;\n"
          "  function D make(int n);\n"
          "    D d = new(n, p + n, q);\n"
          "    return d;\n"
          "  endfunction\n"
          "endclass\n"
          "module t;\n"
          "  U u = new;\n"
          "  D d;\n"
          "  initial begin\n"
          "    automatic int here = 20, out;\n"
          "    d = new(1, here, out);\n"
          "    $display(\"%0d %0d %0d\", d.k, d.v, out);\n"
          "    d = u.make(3);\n"
          "    $display(\"%0d %0d %0d\", d.k, d.v, u.q);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 20 21\n3 9 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassConstructorSim, AConstructorsDefaultIsReadInItsClass) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B #(int P = 4);\n"
          "  static int bs = 5;\n"
          "  static function int bf(); return 6; endfunction\n"
          "endclass\n"
          "class D extends B;\n"
          "  static int s = 2;\n"
          "  static function int f(); return 3; endfunction\n"
          "  int a, b, c, e, g;\n"
          "  function new(int a = super.P, int b = s, int c = f(), int e = "
          "super.bs,\n"
          "               int g = super.bf());\n"
          "    this.a = a; this.b = b; this.c = c; this.e = e; this.g = g;\n"
          "  endfunction\n"
          "  function int m(int a = super.P, int b = s, int c = f(), int e = "
          "super.bs,\n"
          "                 int g = super.bf());\n"
          "    return a * 10000 + b * 1000 + c * 100 + e * 10 + g;\n"
          "  endfunction\n"
          "endclass\n"
          "class X extends D;\n"
          "  function new(); super.new(); endfunction\n"
          "endclass\n"
          "module t;\n"
          "  D d;\n"
          "  X x;\n"
          "  initial begin\n"
          "    d = new;\n"
          "    x = new;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", d.a, d.b, d.c, d.e, d.g);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", x.a, x.b, x.c, x.e, x.g);\n"
          "    $display(\"%0d\", d.m());\n"
          "  end\n"
          "endmodule\n",
          f),
      "4 2 3 5 6\n4 2 3 5 6\n42356\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kNumberedClass =
    "class C;\n"
    "  static int made;\n"
    "  int id;\n"
    "  function new(int n = 0);\n"
    "    made++;\n"
    "    id = made * 10 + n;\n"
    "  endfunction\n"
    "  static function int id_of(C h);\n"
    "    return h == null ? -1 : h.id;\n"
    "  endfunction\n"
    "endclass\n";

void ExpectNumbered(std::string_view source, std::string_view printed) {
  const std::string kSource = std::string(kNumberedClass).append(source);
  SCOPED_TRACE(kSource);
  SimFixture f;
  EXPECT_EQ(RunCapture(kSource, f), printed);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ElementNewSim, AnElementOfAQueueIsGivenANewObject) {
  ExpectNumbered(
      "module t;\n"
      "  C q [$];\n"
      "  initial begin\n"
      "    q[0] = new(1); q[1] = new(2); q[$+1] = new(3); q[1] = new(4);\n"
      "    $display(\"%0d %0d %0d %0d\", q.size(), C::id_of(q[0]),\n"
      "             C::id_of(q[1]), C::id_of(q[2]));\n"
      "    $display(\"%0d\", C::made);\n"
      "  end\n"
      "endmodule\n",
      "3 11 44 33\n"
      "4\n");
}

TEST(ElementNewSim, AnElementOfAFunctionsOrABlocksQueueIsGivenANewObject) {
  ExpectNumbered(
      "module t;\n"
      "  function automatic int ids();\n"
      "    C q [$];\n"
      "    q[0] = new(5); q[1] = new(6);\n"
      "    return C::id_of(q[0]) * 100 + C::id_of(q[1]);\n"
      "  endfunction\n"
      "  initial begin\n"
      "    C b [$];\n"
      "    $display(\"%0d\", ids());\n"
      "    b[0] = new(7);\n"
      "    $display(\"%0d\", C::id_of(b[0]));\n"
      "  end\n"
      "endmodule\n",
      "1526\n"
      "37\n");
}

TEST(ElementNewSim, AnElementOfAQueuePropertyIsGivenANewObject) {
  ExpectNumbered(
      "class H;\n"
      "  C q [$];\n"
      "  static C s [$];\n"
      "  function void fill();\n"
      "    q[0] = new(1); this.q[1] = new(2); s[0] = new(3);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  H h = new;\n"
      "  initial begin\n"
      "    h.fill();\n"
      "    h.q[2] = new(4); h.s[1] = new(5); H::s[2] = new(6);\n"
      "    $display(\"%0d %0d %0d\", C::id_of(h.q[0]), C::id_of(h.q[1]),\n"
      "             C::id_of(h.q[2]));\n"
      "    $display(\"%0d %0d %0d\", C::id_of(H::s[0]), C::id_of(H::s[1]),\n"
      "             C::id_of(H::s[2]));\n"
      "  end\n"
      "endmodule\n",
      "11 22 44\n"
      "33 55 66\n");
}

TEST(ElementNewSim, AnElementOfAStructuresQueueIsGivenANewObject) {
  ExpectNumbered(
      "module t;\n"
      "  typedef struct { int n; C q [$]; } s_t;\n"
      "  s_t s;\n"
      "  initial begin\n"
      "    s.n = 9; s.q[0] = new(1); s.q[1] = new(2); s.q[0] = new(3);\n"
      "    $display(\"%0d %0d %0d %0d\", s.n, s.q.size(), C::id_of(s.q[0]),\n"
      "             C::id_of(s.q[1]));\n"
      "  end\n"
      "endmodule\n",
      "9 2 33 22\n");
}

TEST(ElementNewSim, AnElementOfAStaticArrayPropertyIsGivenANewObject) {
  ExpectNumbered(
      "class H;\n"
      "  static C a [2];\n"
      "  static function void fill(); a[0] = new(1); endfunction\n"
      "endclass\n"
      "module t;\n"
      "  H h = new;\n"
      "  initial begin\n"
      "    H::fill(); H::a[1] = new(2);\n"
      "    $display(\"%0d %0d\", C::id_of(H::a[0]), C::id_of(H::a[1]));\n"
      "    h.a[0] = new(3);\n"
      "    $display(\"%0d %0d\", C::id_of(H::a[0]), C::id_of(H::a[1]));\n"
      "  end\n"
      "endmodule\n",
      "11 22\n"
      "33 22\n");
}

TEST(ElementNewSim, AnElementOfARowIsGivenANewObject) {
  ExpectNumbered(
      "module t;\n"
      "  C a [2][2];\n"
      "  C row [$];\n"
      "  C qq [$][$];\n"
      "  C fq [2][$];\n"
      "  C dd [][];\n"
      "  C h;\n"
      "  initial begin\n"
      "    a[1][0] = new(1);\n"
      "    row[0] = new(2); qq.push_back(row);\n"
      "    qq[0][1] = new(3); qq[0][0] = new(4);\n"
      "    fq[1][0] = new(5);\n"
      "    dd = new[2]; dd[1] = new[2]; dd[1][1] = new(6);\n"
      "    h = a[1][0]; $write(\"%0d \", C::id_of(h));\n"
      "    h = qq[0][0]; $write(\"%0d \", C::id_of(h));\n"
      "    h = qq[0][1]; $write(\"%0d \", C::id_of(h));\n"
      "    h = row[0]; $write(\"%0d \", C::id_of(h));\n"
      "    h = fq[1][0]; $write(\"%0d \", C::id_of(h));\n"
      "    h = dd[1][0]; $write(\"%0d \", C::id_of(h));\n"
      "    h = dd[1][1]; $display(\"%0d\", C::id_of(h));\n"
      "  end\n"
      "endmodule\n",
      "11 44 33 22 55 -1 66\n");
}

TEST(ElementNewSim, AnObjectIsMadeThoughNoElementTakesIt) {
  ExpectNumbered(
      "class H;\n"
      "  C a [2];\n"
      "  C m [int];\n"
      "endclass\n"
      "module t;\n"
      "  H h = new;\n"
      "  C a [2], d [], q [$], m [int];\n"
      "  integer i = 5, x;\n"
      "  int calls;\n"
      "  function automatic int called(); calls++; return calls; endfunction\n"
      "  initial begin\n"
      "    h.a[i] = new(called()); h.a[x] = new;\n"
      "    $display(\"%0d %0d %0d %0d\", C::made, calls, h.a[0] == null,\n"
      "             h.a[1] == null);\n"
      "    h.m[x] = new; m[x] = new(called());\n"
      "    $display(\"%0d %0d %0d %0d\", C::made, calls, h.m.num(), m.num());\n"
      "    a[i] = new; a[x] = new; d[0] = new; q[i] = new;\n"
      "    $display(\"%0d %0d %0d %0d %0d\", C::made, a[0] == null,\n"
      "             a[1] == null, d.size(), q.size());\n"
      "  end\n"
      "endmodule\n",
      "2 1 1 1\n"
      "4 2 0 0\n"
      "8 1 1 0 0\n");
}

TEST(ElementNewSim, AnObjectGivenToAnUnknownKeyIsWarnedOf) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; endclass\n"
                       "  class H; C m [int]; endclass\n"
                       "  H h = new;\n"
                       "  C m [int];\n"
                       "  integer x;\n"
                       "  initial begin\n"
                       "    m[x] = new;\n"
                       "    h.m[x] = new;\n"
                       "    x = 3;\n"
                       "    m[x] = new;\n"
                       "    $display(\"%0d %0d\", m.num(), h.m.num());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 0\n");
  for (uint32_t line : {8U, 9U}) {
    EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                                "associative array index contains x/z", line,
                                "7.8.6"))
        << line;
  }
  EXPECT_FALSE(ReportedWarning(f.diag.Diagnostics(),
                               "associative array index contains x/z", 11,
                               "7.8.6"));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConstructorResult, NewDeclaresNoReturnType) {
  SimFixture f;
  Expr construct;
  construct.kind = ExprKind::kCall;
  construct.text = "new";
  EXPECT_EQ(DeclaredCallResult(&construct, f.ctx), nullptr);
}

}  // namespace
