#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_net_body_places.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(AssocArraySimulation, IndexTypeDeclaredInAClassMakesAnAssociativeArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef int my_t;\n"
                       "class C;\n"
                       "  typedef int idx_t;\n"
                       "  typedef enum {A, B} e_t;\n"
                       "endclass\n"
                       "module top;\n"
                       "  int m [C::idx_t];\n"
                       "  int me [C::e_t];\n"
                       "  int mt [my_t];\n"
                       "  function automatic int cnt(int a [C::idx_t]);\n"
                       "    return a.num() * 10 + a[7];\n"
                       "  endfunction\n"
                       "  function automatic int cnt_t(int a [my_t]);\n"
                       "    return a.num() * 10 + a[3];\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    m[5] = 1; m[7] = 2; me[C::B] = 1; mt[3] = 4;\n"
                       "    $display(\"%0d %0d %0d %0d\", m.num(), me.num(), "
                       "cnt(m), cnt_t(mt));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 1 22 14\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArraySimulation,
     AnIndexTypeSelectedThroughATypedefOfAClassMakesAnAssociativeArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C; typedef int idx_t; endclass\n"
          "package p;\n"
          "  class PC; typedef int idx_t; typedef bit [5:0] b6_t; endclass\n"
          "  typedef PC alias_t;\n"
          "  int pv [p::alias_t::idx_t];\n"
          "endpackage\n"
          "typedef C ualias_t;\n"
          "int uv [ualias_t::idx_t];\n"
          "int uv2 [$unit::ualias_t::idx_t];\n"
          "module top;\n"
          "  import p::*;\n"
          "  typedef C m_t;\n"
          "  typedef m_t m2_t;\n"
          "  int a1 [m_t::idx_t];\n"
          "  int a2 [m2_t::idx_t];\n"
          "  int a3 [alias_t::idx_t];\n"
          "  int a4 [p::alias_t::idx_t];\n"
          "  typedef struct { int sm [m_t::idx_t]; } s_t;\n"
          "  s_t sv;\n"
          "  class H; int hp [m2_t::idx_t]; endclass\n"
          "  function automatic int cnt(int fa [m_t::idx_t]);\n"
          "    return fa.num() * 10 + fa[-5];\n"
          "  endfunction\n"
          "  p::alias_t::b6_t e;\n"
          "  m2_t::idx_t g;\n"
          "  initial begin\n"
          "    automatic H h = new;\n"
          "    int bl [m2_t::idx_t];\n"
          "    a1[-5] = 1; a1[7] = 2; a2[100000] = 3; a3[-1] = 4; a4[2] = 5;\n"
          "    sv.sm[42] = 8; h.hp[-42] = 9; bl[1000] = 10;\n"
          "    p::pv[-3] = 11; uv[33] = 12; uv2[-33] = 13;\n"
          "    $display(\"%0d %0d %0d %0d\", a1.num(), a2.num(), a3.num(), "
          "a4.num());\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", sv.sm.num(), h.hp.num(), "
          "bl.num(), p::pv.num(), uv.num(), uv2.num());\n"
          "    $display(\"%0d %0d %0d %0d %0d\", cnt(a1), a1.exists(5), "
          "a2[100000], h.hp[-42], uv2[-33]);\n"
          "    $display(\"%0d %0d\", $bits(e), $bits(g));\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 1 1 1\n1 1 1 1 1 1\n21 0 3 9 13\n6 32\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArraySimulation,
     APackagesIndexTypeNamedThroughItsOwnClassMakesAnAssociativeArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  class PC; typedef int idx_t; endclass\n"
                       "  typedef PC alias_t;\n"
                       "  int y [PC::idx_t];\n"
                       "  int z [alias_t::idx_t];\n"
                       "endpackage\n"
                       "module top;\n"
                       "  initial begin\n"
                       "    p::y[-1] = 1; p::y[100000] = 2; p::z[-3] = 3;\n"
                       "    $display(\"%0d %0d %0d %0d\", p::y.num(), "
                       "p::z.num(), p::y[100000], p::z[-3]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 1 2 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArraySimulation, DynamicElementCreation) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[5] = 42;\n"
      "    result = aa[5];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 42u);
}

TEST(AssocArraySimulation, MultipleElements) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[1] = 10;\n"
      "    aa[2] = 20;\n"
      "    aa[3] = 30;\n"
      "    result = aa[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(AssocArraySimulation, OverwriteElement) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[7] = 100;\n"
      "    aa[7] = 200;\n"
      "    result = aa[7];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 200u);
}

TEST(AssocArraySimulation, NoStorageAllocatedUntilUsed) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int result;\n"
      "  initial result = aa.size();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(AssocArraySimulation, RefArgAllocatesNonexistentEntry) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int result;\n"
      "  task automatic inc_ref(ref int x);\n"
      "    x = x + 1;\n"
      "  endtask\n"
      "  initial begin\n"
      "    inc_ref(aa[5]);\n"
      "    result = aa.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1u);
}

TEST(AssocArraySimulation, VectorElementStoredAndRead) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] aa[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[3] = 8'hAB;\n"
      "    result = aa[3];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0xABu);
}

TEST(AssocArraySimulation, WholeArrayCopyDuplicatesEntries) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int bb[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[3] = 77;\n"
      "    bb = aa;\n"
      "    result = bb[3];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 77u);
}

TEST(AssocArraySimulation, AssocElementWriteWakesAnEventControlOnThatElement) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] aa[int];\n"
      "  int woke;\n"
      "  always @(aa[3]) woke = woke + 1;\n"
      "  initial begin\n"
      "    woke = 0;\n"
      "    #1 aa[3] = 8'hF0;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      "woke");
  EXPECT_EQ(v, 1u);
}

TEST(AssocArraySimulation,
     AssocElementBitSelectWriteWakesAnEventControlOnThatElement) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] aa[int];\n"
      "  int woke;\n"
      "  always @(aa[3]) woke = woke + 1;\n"
      "  initial begin\n"
      "    woke = 0;\n"
      "    #1 aa[3] = 8'hF0;\n"
      "    #1 aa[3][3:0] = 4'hA;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      "woke");
  EXPECT_EQ(v, 2u);
}

TEST(AssocArraySimulation, AssocElementWriteWakesAnAlwaysCombThatReadsIt) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] aa[int];\n"
      "  logic [7:0] b;\n"
      "  always_comb b = aa[3];\n"
      "  initial begin\n"
      "    #1 aa[3] = 8'hF0;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      "b");
  EXPECT_EQ(v, 0xF0u);
}

TEST(AssocArraySimulation, ADeclarationInsideAFunctionBuildsTheArray) {
  auto v = RunAndGet(
      "module t;\n"
      "  int result;\n"
      "  function int keep();\n"
      "    int aa [int];\n"
      "    aa[7] = 42;\n"
      "    return aa[7];\n"
      "  endfunction\n"
      "  initial result = keep();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 42u);
}

TEST(AssocArraySimulation, ACopyBetweenTwoDeclaredInsideAFunction) {
  auto v = RunAndGet(
      "module t;\n"
      "  int result;\n"
      "  function int copy();\n"
      "    int src [int];\n"
      "    int dst [int];\n"
      "    src[7] = 42;\n"
      "    dst = src;\n"
      "    return dst[7];\n"
      "  endfunction\n"
      "  initial result = copy();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 42u);
}

TEST(AssocArraySimulation, AStringKeyedArrayInsideAFunctionKeysByTheString) {
  auto v = RunAndGet(
      "module t;\n"
      "  int result;\n"
      "  function int keyed();\n"
      "    int aa [string];\n"
      "    aa[\"seven\"] = 42;\n"
      "    return aa[\"seven\"];\n"
      "  endfunction\n"
      "  initial result = keyed();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 42u);
}

TEST(AssocArraySimulation, TheSameDeclarationAmongAModulesItemsStillBuildsOne) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa [int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[7] = 42;\n"
      "    result = aa[7];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 42u);
}

TEST(AssocArraySimulation,
     AMemberSelectedOnAnElementOfADeclaredArrayOfHandlesReadsItsObject) {
  auto v = RunAndGet(
      "class C;\n"
      "  int v;\n"
      "  function new(int x); v = x; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C m[string];\n"
      "  int result;\n"
      "  initial begin\n"
      "    m[\"a\"] = new(5);\n"
      "    m[\"b\"] = new(6);\n"
      "    result = m[\"a\"].v;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 5u);
}

TEST(AssocArraySimulation,
     AMethodCalledOnAnElementOfADeclaredArrayOfHandlesRunsOnItsObject) {
  auto v = RunAndGet(
      "class C;\n"
      "  int v;\n"
      "  function new(int x); v = x; endfunction\n"
      "  function int m(); return v + 1; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C m[string];\n"
      "  int result;\n"
      "  initial begin\n"
      "    m[\"a\"] = new(5);\n"
      "    m[\"b\"] = new(7);\n"
      "    result = m[\"a\"].m();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 6u);
}

TEST(AssocArraySimulation,
     AnIntKeyedArrayOfHandlesReachesTheObjectUnderEachKey) {
  auto v = RunAndGet(
      "class C;\n"
      "  int v;\n"
      "  function new(int x); v = x; endfunction\n"
      "  function int m(); return v + 1; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C q[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    q[3] = new(7);\n"
      "    q[4] = new(9);\n"
      "    result = q[3].v * 10 + q[4].m();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 80u);
}

TEST(AssocArraySimulation, ChildInstanceIntKeyedArrayHoldsItsElements) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module M;\n"
      "  int aa[int];\n"
      "  int r;\n"
      "  initial begin\n"
      "    aa[5] = 42;\n"
      "    aa[9] = 17;\n"
      "    r = aa[9] * 100 + aa.num();\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  M m();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* r = f.ctx.FindVariable("m.r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 1702u);
}

TEST(AssocArraySimulation, ChildInstanceStringKeyedArrayHoldsItsElements) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module M;\n"
      "  int sa[string];\n"
      "  int r, s;\n"
      "  initial begin\n"
      "    s = 0;\n"
      "    sa[\"k\"] = 3;\n"
      "    sa[\"j\"] = 4;\n"
      "    sa[\"l\"] = 5;\n"
      "    foreach (sa[key]) s = s + sa[key];\n"
      "    r = sa.size() * 100 + s;\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  M m();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* r = f.ctx.FindVariable("m.r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 312u);
}

static std::string AssocPropertyDesign(std::string_view rest) {
  return "class C;\n"
         "  int v;\n"
         "  function new(int x); v = x; endfunction\n"
         "endclass\n"
         "class H;\n"
         "  C m[string];\n"
         "  function int go();\n"
         "    m[\"b\"] = new(5);\n"
         "    return m[\"b\"].v;\n"
         "  endfunction\n"
         "endclass\n" +
         std::string(rest);
}

TEST(AssocArraySimulation, AssocPropertyOfHandlesConstructedThroughAHandle) {
  EXPECT_EQ(RunAndGet(AssocPropertyDesign("module t;\n"
                                          "  H x = new;\n"
                                          "  int result;\n"
                                          "  initial begin\n"
                                          "    x.m[\"a\"] = new(5);\n"
                                          "    result = x.m[\"a\"].v;\n"
                                          "  end\n"
                                          "endmodule\n"),
                      "result"),
            5u);
}

TEST(AssocArraySimulation, AssocPropertyOfHandlesConstructedInAMethod) {
  EXPECT_EQ(RunAndGet(AssocPropertyDesign("module t;\n"
                                          "  H x = new;\n"
                                          "  int result;\n"
                                          "  initial result = x.go();\n"
                                          "endmodule\n"),
                      "result"),
            5u);
}

TEST(AssocArraySimulation, ModuleVariableThroughAnAssocTypedefIsAnAssocArray) {
  SimFixture f;
  auto out = RunCapture(
      "typedef bit ie_t[int];\n"
      "module t;\n"
      "  ie_t x;\n"
      "  initial begin\n"
      "    x[5] = 1;\n"
      "    x[9] = 1;\n"
      "    $display(\"num=%0d\", x.num());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "num=2\n");
}

TEST(AssocArraySimulation, ProceduralLocalThroughAnAssocTypedefIsAnAssocArray) {
  SimFixture f;
  auto out = RunCapture(
      "typedef bit ie_t[int];\n"
      "module t;\n"
      "  initial begin\n"
      "    ie_t y;\n"
      "    y[2] = 1;\n"
      "    y[7] = 1;\n"
      "    y[11] = 1;\n"
      "    $display(\"num=%0d\", y.num());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "num=3\n");
}

TEST(AssocArraySimulation, MethodLocalThroughAUnitAssocTypedefIsAnAssocArray) {
  SimFixture f;
  auto out = RunCapture(
      "typedef bit ue_t[int];\n"
      "class K;\n"
      "  function int f();\n"
      "    ue_t u;\n"
      "    u[3] = 1;\n"
      "    u[4] = 1;\n"
      "    return u.num();\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  initial begin static K k = new; $display(\"num=%0d\", k.f()); end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "num=2\n");
}

TEST(AssocArraySimulation, AssocOfAssocKeepsAnInnerArrayPerKey) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int m[string][int];\n"
      "  initial begin\n"
      "    m[\"a\"][1] = 41; m[\"a\"][2] = 42; m[\"b\"][9] = 9;\n"
      "    $display(\"%0d %0d %0d %0d\", m.num(), m[\"a\"].num(), "
      "m[\"b\"].num(),\n"
      "             m[\"a\"][2]);\n"
      "    $display(\"%0d %0d %0d\", m[\"a\"].exists(2), m[\"b\"].exists(2),\n"
      "             m[\"b\"][9]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 2 1 42\n1 0 9\n");
}

TEST(AssocArraySimulation, AnElementReadsWithTheElementTypesSignedness) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int aa[int];\n"
      "  int as[string];\n"
      "  bit [31:0] ua[int];\n"
      "  int mm[string][int];\n"
      "  bit [31:0] u;\n"
      "  initial begin\n"
      "    int ba[int];\n"
      "    bit [31:0] bu[int];\n"
      "    u = 32'hFFFFFFFD;\n"
      "    aa[0] = u; as[\"k\"] = u; ua[0] = -3; mm[\"k\"][0] = u;\n"
      "    ba[0] = u; bu[0] = -3;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", aa[0] < 0, as[\"k\"] < 0,\n"
      "             ua[0] < 0, mm[\"k\"][0] < 0, ba[0] < 0, bu[0] < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1 0 1 1 0\n");
}

TEST(AssocArraySimulation, AStringOrRealElementReadsAsItsOwnType) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  string sa[int];\n"
      "  real ra[string];\n"
      "  string s = \"hey\";\n"
      "  real r = -1.25;\n"
      "  initial begin\n"
      "    sa[1] = s; ra[\"k\"] = r;\n"
      "    $display(\"%s %0.2f %0d\", sa[1], ra[\"k\"], ra[\"k\"] < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "hey -1.25 1\n");
}

TEST(AssocArraySimulation, AStringMethodReadsTheElementsText) {
  SimFixture f;
  auto out = RunCapture(
      "package p;\n"
      "  string ps[int];\n"
      "endpackage\n"
      "module t;\n"
      "  import p::*;\n"
      "  string sa[int];\n"
      "  string sk[string];\n"
      "  initial begin\n"
      "    string sb[byte];\n"
      "    sa[1] = \"hi\"; sk[\"k\"] = \"wxyz\"; sb[2] = \"abc\";\n"
      "    ps[0] = \"pqrst\";\n"
      "    $display(\"%0d %0d %0d %0d\", sa[1].len(), sk[\"k\"].len(),\n"
      "             sb[2].len(), ps[0].len());\n"
      "    $display(\"%s %s %0d\", sa[1].toupper(), sk[\"k\"].substr(1, 2),\n"
      "             sb[2].getc(1));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 4 3 5\nHI xy 98\n");
}

TEST(AssocArraySimulation, AnElementOfAPackageAssociativeArrayReadsSigned) {
  SimFixture f;
  auto out = RunCapture(
      "package p;\n"
      "  int aa[int];\n"
      "endpackage\n"
      "module t;\n"
      "  bit [31:0] u;\n"
      "  initial begin\n"
      "    u = 32'hFFFFFFFD;\n"
      "    p::aa[0] = u;\n"
      "    $display(\"%0d\", p::aa[0] < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1\n");
}

TEST(AssocArraySimulation, AnElementOfAnAssociativeArrayFormalReadsSigned) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int x[int];\n"
      "  bit [31:0] u;\n"
      "  function int negative(int a[int]);\n"
      "    return a[0] < 0;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    u = 32'hFFFFFFFD;\n"
      "    x[0] = u;\n"
      "    $display(\"%0d\", negative(x));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1\n");
}

TEST(AssocArraySimulation, AnElementOfAnAssociativeArrayPropertyReadsSigned) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  class C;\n"
      "    int m[int];\n"
      "  endclass\n"
      "  C c, d;\n"
      "  bit [31:0] u;\n"
      "  initial begin\n"
      "    u = 32'hFFFFFFFD;\n"
      "    c = new;\n"
      "    c.m[0] = u;\n"
      "    d = new c;\n"
      "    $display(\"%0d %0d\", c.m[0] < 0, d.m[0] < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1\n");
}

TEST(AssocArraySimulation, ElementsThatAreFixedSizeArraysKeepTheirValues) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int af[int][2];\n"
      "  logic [3:0] lf[string][1:0];\n"
      "  int am[int][2][3];\n"
      "  int row[2];\n"
      "  initial begin\n"
      "    af[1][0] = 5; af[1][1] = 6; af[4] = '{7, 8};\n"
      "    lf[\"a\"][1] = 4'h3;\n"
      "    am[0][1][2] = 9;\n"
      "    row = af[4];\n"
      "    $display(\"%0d %0d %0d %0d %0d\", af.num(), af[1][0], af[1][1],\n"
      "             af[4][0], row[1]);\n"
      "    $display(\"%p %p %p\", af, lf, am);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "2 5 6 7 8\n"
            "'{1:'{5, 6}, 4:'{7, 8}} '{\"a\":'{3, x}} "
            "'{0:'{'{0, 0, 0}, '{0, 0, 9}}}\n");
}

TEST(AssocArraySimulation, ATwoDimensionalElementIsStoredAndReadWhole) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int TZ [1:0][0:2];\n"
                       "  TZ od = '{'{1, 2, 3}, '{4, 5, 6}};\n"
                       "  int a [int][1:0][0:2];\n"
                       "  int s [string][1:0][0:2];\n"
                       "  TZ back;\n"
                       "  initial begin\n"
                       "    a[5] = od;\n"
                       "    s[\"k\"] = od;\n"
                       "    back = a[5];\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", a[5][1][2], "
                       "a[5][0][0], s[\"k\"][0][1], back[1][0], a.num());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 4 5 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssociativeArraySim, ClauseDeclarationsHoldTheirEntries) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class myClass; endclass\n"
                 "module t;\n"
                 "  integer i_array [*]; bit [20:0] array_b [string];\n"
                 "  event ev_array [myClass]; myClass c;\n"
                 "  initial begin\n"
                 "    i_array[40'h1_0000_0000] = 3; i_array[3] = 4;\n"
                 "    array_b[\"a_string_literal_key_longer_than_32_chars\"] = "
                 "21'h1abcd;\n"
                 "    c = new;\n"
                 "    fork begin @(ev_array[c]); $display(\"woke\"); end "
                 "join_none\n"
                 "    #1 -> ev_array[c]; #1;\n"
                 "    $display(\"%0d %0d %h\", i_array.num(), "
                 "i_array[40'h1_0000_0000], "
                 "array_b[\"a_string_literal_key_longer_than_32_chars\"]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "woke\n2 3 01abcd\n");
}

TEST(AssocArraySimulation,
     DISABLED_ClassHandleInANestedAssociativeArrayIsConstructedAndReadInPlace) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C; int x = 7; endclass\n"
      "module m;\n"
      "  C m2[string][int];\n"
      "  C o, l;\n"
      "  int r1, r2, r3;\n"
      "  initial begin\n"
      "    m2[\"k\"][0] = new;\n"
      "    l = m2[\"k\"][0];\n"
      "    if (l != null) r1 = l.x;\n"
      "    o = new;\n"
      "    m2[\"j\"][1] = o;\n"
      "    l = m2[\"j\"][1];\n"
      "    if (l != null) r2 = l.x;\n"
      "    r3 = m2[\"j\"][1].x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 7u}, {"r2", 7u}, {"r3", 7u}});
}

TEST(AssocArraySimulation,
     ClassHandleInASingleLevelArrayAndAnIntInANestedOneAreHeld) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C; int x = 7; endclass\n"
      "module m;\n"
      "  C m1[int];\n"
      "  int i2[string][int];\n"
      "  C l;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    m1[0] = new;\n"
      "    l = m1[0];\n"
      "    if (l != null) r1 = l.x;\n"
      "    i2[\"k\"][0] = 5;\n"
      "    r2 = i2[\"k\"][0];\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 7u}, {"r2", 5u}});
}

constexpr std::string_view kAssocsOfAssocs =
    "  typedef bit [3:0] k_t;\n"
    "  int ai [int][string];\n"
    "  int as [string][int];\n"
    "  int aw [int][*];\n"
    "  int ak [int][k_t];\n";

std::string AssocsOfAssocsReads(std::string_view prefix) {
  return std::format(
      "  initial begin\n"
      "    {0}ai[1][\"k\"] = 4; {0}ai[1][\"m\"] = 5; {0}ai[2][\"k\"] = 6;\n"
      "    {0}as[\"x\"][-3] = 7; {0}aw[1][8'hA5] = 8; {0}ak[1][20] = 9;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", {0}ai[1][\"k\"], "
      "{0}ai.num(),\n"
      "        {0}ai[1].num(), {0}ai[1].exists(\"m\"), "
      "{0}ai[2].exists(\"m\"),\n"
      "        {0}ai[2][\"k\"]);\n"
      "    $display(\"%0d %0d %0d %0d\", {0}as[\"x\"][-3], {0}aw[1][8'hA5],\n"
      "        {0}ak[1][4], {0}ak[1].num());\n"
      "  end\n",
      prefix);
}

TEST(AssocArraySimulation,
     APackagesOrTheUnitsAssocOfAssocKeepsAnInnerArrayPerKey) {
  const std::string kPlaces[] = {
      std::format("package pk;\n{}endpackage\nmodule t;\n{}endmodule\n",
                  kAssocsOfAssocs, AssocsOfAssocsReads("pk::")),
      std::format("package pk;\n{}endpackage\nmodule t;\n  import pk::*;\n"
                  "{}endmodule\n",
                  kAssocsOfAssocs, AssocsOfAssocsReads("")),
      std::format("{}module t;\n{}endmodule\n", kAssocsOfAssocs,
                  AssocsOfAssocsReads("")),
      std::format("module t;\n{}{}endmodule\n", kAssocsOfAssocs,
                  AssocsOfAssocsReads("")),
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "4 2 2 1 0 6\n7 8 9 1\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(AssocArraySimulation, AnEntryWrittenByIndexTakesTheElementsType) {
  ExpectPrintedInEveryNetBodyPlace(
      "",
      "  logic [3:0] aa [int];\n"
      "  logic [3:0] sa [string];\n"
      "  logic signed [3:0] ga [int];\n"
      "  bit [3:0] ba [int];\n"
      "  int ia [int];\n"
      "  real ra [int];\n"
      "  bit [99:0] wa [int];\n"
      "  initial begin\n"
      "    aa[1] = 8'hAB; aa[2] = 4'h5; aa[3] = 4'b1x0z;\n"
      "    sa[\"k\"] = 8'hAB; ga[1] = 8'sh7F; ba[1] = 4'b1x0z;\n"
      "    ia[1] = 2.5; ra[1] = 3; wa[1] = 4'h5; wa[1][70:68] = 3'b111;\n"
      "    $display(\"%h %h %b %h %0d %b %0d %.1f %h\", aa[1], aa[2], aa[3],\n"
      "        sa[\"k\"], ga[1], ba[1], ia[1], ra[1], wa[1]);\n"
      "  end\n",
      "b 5 1x0z b -1 1000 3 3.0 0000000700000000000000005\n");
}

TEST(AssocArraySimulation,
     APackagesUnitsOrFormalsEntryWrittenByIndexTakesTheElementsType) {
  for (const char* src :
       {"package pk; logic [3:0] a [int]; endpackage\n"
        "module t; initial begin\n"
        "  pk::a[1] = 8'hAB; $display(\"%h\", pk::a[1]);\nend endmodule\n",
        "package pk; logic [3:0] a [int]; endpackage\n"
        "module t; import pk::*; initial begin\n"
        "  a[1] = 8'hAB; $display(\"%h\", a[1]);\nend endmodule\n",
        "logic [3:0] a [int];\n"
        "module t; initial begin\n"
        "  a[1] = 8'hAB; $display(\"%h\", a[1]);\nend endmodule\n",
        "module t; logic [3:0] a [int];\n"
        "  function automatic void show(logic [3:0] f [int]);\n"
        "    f[1] = 8'hAB; $display(\"%h\", f[1]);\n"
        "  endfunction\n"
        "  initial begin a[2] = 1; show(a); end\nendmodule\n",
        "module t; initial begin : b\n"
        "  automatic logic [3:0] a [int];\n"
        "  a[1] = 8'hAB; $display(\"%h\", a[1]);\nend endmodule\n"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "b\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(AssocArraySimulation, APropertysEntryWrittenByIndexTakesTheElementsType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class H; int v = 7; endclass\n"
                 "class C;\n"
                 "  logic [3:0] a [int];\n"
                 "  real r [int];\n"
                 "  string s [int];\n"
                 "  H h [int];\n"
                 "endclass\n"
                 "module t;\n"
                 "  C c = new;\n"
                 "  initial begin\n"
                 "    c.a[1] = 8'hAB; c.r[1] = 3; c.s[1] = \"a long string\";\n"
                 "    c.h[1] = new;\n"
                 "    $display(\"%h %.1f %s %0d\", c.a[1], c.r[1], c.s[1],\n"
                 "        c.h[1].v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "b 3.0 a long string 7\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArraySimulation,
     AnInheritedPropertysEntryTakesTheTypeTheBaseClassIsGiven) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct packed {logic [3:0] a; logic [3:0] b;} p_t;\n"
          "class B #(type T = int); T a [int]; T n [int][int]; endclass\n"
          "class L extends B #(longint); endclass\n"
          "class R extends B #(real); endclass\n"
          "class S extends B #(string); endclass\n"
          "class P extends B #(p_t); endclass\n"
          "class I extends B; endclass\n"
          "class G #(type U = byte) extends B #(U); endclass\n"
          "class D #(type V = int) extends B #(V); endclass\n"
          "module t;\n"
          "  L l = new, m;\n"
          "  R r = new;\n"
          "  S s = new;\n"
          "  P p = new;\n"
          "  I i = new;\n"
          "  G #(bit [3:0]) g = new;\n"
          "  D d = new;\n"
          "  initial begin\n"
          "    m = new l;\n"
          "    l.a[1] = 64'd4294967298; m.n[1][2] = 64'd4294967299;\n"
          "    r.a[1] = 2.5; r.a[2] = 3; s.a[1] = \"a long string\";\n"
          "    p.a[1] = 12'hABC; i.a[1] = 64'd4294967298; g.a[1] = 8'hAB;\n"
          "    d.a[1] = -5;\n"
          "    $display(\"%0d %0d %.1f %.1f %s\", l.a[1], m.n[1][2], r.a[1],\n"
          "        r.a[2], s.a[1]);\n"
          "    $display(\"%h %0d %h %0d %0d\", p.a[1], i.a[1], g.a[1], "
          "d.a[1],\n"
          "        d.a.num());\n"
          "  end\n"
          "endmodule\n",
          f),
      "4294967298 4294967299 2.5 3.0 a long string\nbc 2 b -5 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArraySimulation, AMembersEntryTakesTheElementsTypeAndStates) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef logic [3:0] n_t;\n"
          "  typedef enum logic [1:0] {A, B} e_t;\n"
          "  typedef struct packed {logic [3:0] a; logic [3:0] b;} p_t;\n"
          "  typedef struct {int a; int b;} u_t;\n"
          "  struct {\n"
          "    n_t n [int]; e_t e [int]; p_t p [int]; bit [3:0] b [int];\n"
          "    real r [int]; u_t u [int];\n"
          "  } s;\n"
          "  initial begin\n"
          "    s.n[1] = 8'hAB; s.n[2] = 4'b1x0z; s.e[1] = B;\n"
          "    s.p[1] = 12'hABC; s.p[2] = 8'hxC; s.b[1] = 4'b1x01;\n"
          "    s.r[1] = 3; s.u[1] = '{5, 6};\n"
          "    $display(\"%h %b %0d %h %h %b %.1f %0d %0d\", s.n[1],\n"
          "        s.n[2], s.e[1], s.p[1], s.p[2], s.b[1], s.r[1],\n"
          "        s.u[1].a, s.u[1].b);\n"
          "    $display(\"%b %b %b\", s.n[9], s.e[9], s.p[9]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "b 1x0z 1 bc xc 1001 3.0 5 6\nxxxx xx xxxxxxxx\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArraySimulation, ATypedefOfTwoModulesKeepsItsTypeInEach) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module a; typedef string e_t; e_t x [int];\n"
                       "  initial begin x[1] = \"a long string\";\n"
                       "    $display(\"%s\", x[1]); end\nendmodule\n"
                       "module b; typedef logic [3:0] e_t; e_t x [int];\n"
                       "  initial begin #1 x[1] = 8'hAB;\n"
                       "    $display(\"%h\", x[1]); end\nendmodule\n"
                       "module c; typedef real e_t; e_t x [int];\n"
                       "  initial begin #2 x[1] = 3;\n"
                       "    $display(\"%.1f\", x[1]); end\nendmodule\n"
                       "module t; a u(); b v(); c w(); endmodule\n",
                       f),
            "a long string\nb\n3.0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArraySimulation, ABlockLocalArrayOfAStructureTypedefReadsMembers) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} u_t;\n"
                       "  initial begin\n"
                       "    u_t aa [string];\n"
                       "    aa[\"x\"] = '{5, 6};\n"
                       "    $display(\"%0d %0d\", aa[\"x\"].a, aa[\"x\"].b);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 6\n");
}

}  // namespace
