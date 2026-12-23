#include <gtest/gtest.h>

#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(ArrayLiteralSim, APatternFillsADynamicArrayProperty) {
  const char* src =
      "module t;\n"
      "  class P;\n"
      "    byte d[];\n"
      "    function void f(); d = new[3]; d = '{4, 5, 6}; endfunction\n"
      "  endclass\n"
      "  P p;\n"
      "  int n, e0, e1, e2, m0, m2, shorter;\n"
      "  initial begin\n"
      "    p = new;\n"
      "    p.d = new[3];\n"
      "    p.d = '{1, 2, 3};\n"
      "    n = p.d.size(); e0 = p.d[0]; e1 = p.d[1]; e2 = p.d[2];\n"
      "    p.f();\n"
      "    m0 = p.d[0]; m2 = p.d[2];\n"
      "    p.d = '{1, 2};\n"
      "    shorter = p.d.size();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "n"), 3u);
  EXPECT_EQ(RunAndGet(src, "e0"), 1u);
  EXPECT_EQ(RunAndGet(src, "e1"), 2u);
  EXPECT_EQ(RunAndGet(src, "e2"), 3u);
  EXPECT_EQ(RunAndGet(src, "m0"), 4u);
  EXPECT_EQ(RunAndGet(src, "m2"), 6u);
  EXPECT_EQ(RunAndGet(src, "shorter"), 2u);
}

TEST(ArrayLiteralSim, AReplicationSizesADynamicArrayProperty) {
  const char* src =
      "module t;\n"
      "  class P; int d[]; endclass\n"
      "  P p;\n"
      "  int n, e4, e5;\n"
      "  initial begin\n"
      "    p = new;\n"
      "    p.d = '{3{7, 8}};\n"
      "    n = p.d.size(); e4 = p.d[4]; e5 = p.d[5];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "n"), 6u);
  EXPECT_EQ(RunAndGet(src, "e4"), 7u);
  EXPECT_EQ(RunAndGet(src, "e5"), 8u);
}

TEST(ArrayLiteralSim, APatternInitializesADynamicArrayProperty) {
  const char* src =
      "module t;\n"
      "  class P; byte i[] = '{9, 8, 7}; int r[] = '{2{5}}; endclass\n"
      "  P p;\n"
      "  int n, e0, e2, rn, r1;\n"
      "  initial begin\n"
      "    p = new;\n"
      "    n = p.i.size(); e0 = p.i[0]; e2 = p.i[2];\n"
      "    rn = p.r.size(); r1 = p.r[1];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "n"), 3u);
  EXPECT_EQ(RunAndGet(src, "e0"), 9u);
  EXPECT_EQ(RunAndGet(src, "e2"), 7u);
  EXPECT_EQ(RunAndGet(src, "rn"), 2u);
  EXPECT_EQ(RunAndGet(src, "r1"), 5u);
}

TEST(ArrayLiteralSim, APatternFillsASubarraySelect) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int mg[2][3];\n"
      "  int m3[2][2][2];\n"
      "  initial begin\n"
      "    mg[1] = '{6, 4, 9};\n"
      "    mg[0] = '{default: 7};\n"
      "    m3[1] = '{'{1, 2}, '{3, 4}};\n"
      "    m3[0][1] = '{5, 6};\n"
      "    $display(\"%p %p\", mg, m3);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "'{'{7, 7, 7}, '{6, 4, 9}} '{'{'{0, 0}, '{5, 6}}, '{'{1, 2}, '{3, "
            "4}}}\n");
}

TEST(ArrayLiteralSim, ANestedPatternFillsAMultidimensionalArrayProperty) {
  SimFixture f;
  auto out = RunCapture(
      "class H;\n"
      "  int g[2][3];\n"
      "  int i[2][3] = '{'{1, 2, 3}, '{4, 5, 6}};\n"
      "  static int s[2][2] = '{'{1, 2}, '{3, 4}};\n"
      "  function void fill(); g = '{'{1, 2, 3}, '{4, 5, 6}}; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  initial begin\n"
      "    automatic H h = new;\n"
      "    automatic H k = new;\n"
      "    automatic H m = new;\n"
      "    h.g = '{'{1, 2, 3}, '{4, 5, 6}};\n"
      "    k.fill();\n"
      "    m.g = '{default: 9};\n"
      "    $display(\"%0d %0d %0d %0d\", h.g[0][0], h.g[0][1], h.g[1][0], "
      "h.g[1][2]);\n"
      "    $display(\"%0d %0d %0d %0d\", k.g[0][2], k.g[1][1], h.i[0][0], "
      "h.i[1][2]);\n"
      "    $display(\"%0d %0d %0d %0d\", m.g[0][0], m.g[1][2], H::s[1][0],\n"
      "             H::s[0][1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 2 4 6\n3 5 1 6\n9 9 3 2\n");
}

TEST(ArrayLiteralSim, APatternFillsASubarrayOfAClassProperty) {
  SimFixture f;
  auto out = RunCapture(
      "class H;\n"
      "  int g[2][3];\n"
      "  function void low(); g[0] = '{4, 5, 6}; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  initial begin\n"
      "    automatic H s = new;\n"
      "    s.g[1] = '{7, 8, 9};\n"
      "    s.low();\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", s.g[0][0], s.g[0][1], "
      "s.g[0][2], s.g[1][0], s.g[1][1], s.g[1][2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4 5 6 7 8 9\n");
}

TEST(ArrayLiteralSim, AConcatenationReplicationItemInitializesOneElement) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  logic [15:0] a [1] = '{ {2{8'h12}} };\n"
      "  logic [15:0] m [2][1] = '{ '{ {2{8'h34}} }, '{16'h5678} };\n"
      "  initial $display(\"%h %h %h\", a[0], m[0][0], m[1][0]);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1212 3434 5678\n");
}

TEST(ArrayLiteralSim, AConcatenationReplicationItemAssignsOneElement) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  logic [15:0] a [1];\n"
      "  logic [15:0] m [2][1];\n"
      "  initial begin\n"
      "    a = '{ {2{8'h12}} };\n"
      "    m = '{ '{ {2{8'h34}} }, '{16'h5678} };\n"
      "    $display(\"%h %h %h\", a[0], m[0][0], m[1][0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1212 3434 5678\n");
}

TEST(ArrayLiteralSim, AConcatenationReplicationItemSizesADynamicArrayToOne) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  class P; logic [15:0] d[]; endclass\n"
      "  P p;\n"
      "  initial begin\n"
      "    p = new;\n"
      "    p.d = '{ {2{8'h12}} };\n"
      "    $display(\"%0d %h\", p.d.size(), p.d[0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1212\n");
}

TEST(ArrayLiteralSim, AnArrayEqualsAConcatenationReplicationItem) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef logic [15:0] one_t [1];\n"
      "  one_t c = '{16'h1212};\n"
      "  initial $display(\"%0d\", c == one_t'{ {2{8'h12}} });\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1\n");
}

TEST(ArrayLiteralSim, AConcatenationReplicationItemFillsOneMemberElement) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; logic [15:0] v[2]; } rec_t;\n"
      "  rec_t r;\n"
      "  initial begin\n"
      "    r = '{5, '{ {2{8'h12}}, 16'h3456 }};\n"
      "    $display(\"%0d %h %h\", r.n, r.v[0], r.v[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5 1212 3456\n");
}

TEST(ArrayLiteralSim, TheLastOfTwoMatchingTypeKeysGivesTheValue) {
  const char* src =
      "module t;\n"
      "  int d[2] = '{int: 3, int: 7};\n"
      "  int a[2];\n"
      "  int a0, d1;\n"
      "  initial begin a = '{int: 1, int: 2}; a0 = a[0]; d1 = d[1]; end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a0"), 2u);
  EXPECT_EQ(RunAndGet(src, "d1"), 7u);
}

TEST(ArrayLiteralSim, ADefaultFillsAStructureElementMemberByMember) {
  const char* src =
      "typedef struct packed { byte a, b; } s_t;\n"
      "module t;\n"
      "  s_t pv = 16'h1234;\n"
      "  s_t brr[2] = '{default: 1};\n"
      "  s_t arr[2], crr[2];\n"
      "  int a0, b1, c1;\n"
      "  initial begin\n"
      "    arr = '{default: 1};\n"
      "    crr = '{default: pv};\n"
      "    a0 = arr[0]; b1 = brr[1]; c1 = crr[1];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a0"), 0x0101u);
  EXPECT_EQ(RunAndGet(src, "b1"), 0x0101u);
  EXPECT_EQ(RunAndGet(src, "c1"), 0x1234u);
}

TEST(ArrayLiteralSim, ATypedefKeySetsTheElementsOfItsType) {
  const char* src =
      "typedef logic [7:0] byte_t;\n"
      "module t;\n"
      "  byte_t arr[3];\n"
      "  byte_t ini[2] = '{byte_t: 8'h5};\n"
      "  logic [7:0] la[2];\n"
      "  int a0, a2, i1, l1;\n"
      "  initial begin\n"
      "    arr = '{byte_t: 8'h1};\n"
      "    la = '{byte_t: 8'h7};\n"
      "    a0 = arr[0]; a2 = arr[2]; i1 = ini[1]; l1 = la[1];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a0"), 1u);
  EXPECT_EQ(RunAndGet(src, "a2"), 1u);
  EXPECT_EQ(RunAndGet(src, "i1"), 5u);
  EXPECT_EQ(RunAndGet(src, "l1"), 7u);
}

TEST(ArrayLiteralSim, ATypeKeyMatchesAnElementOfItsFullType) {
  const char* src =
      "module t;\n"
      "  logic [7:0] lv[2];\n"
      "  bit signed [31:0] bs[2] = '{int: 5, default: 0};\n"
      "  bit [31:0] bu[2];\n"
      "  int l0, s1, u1;\n"
      "  initial begin\n"
      "    lv = '{logic: 8'hCD, default: 8'h0};\n"
      "    bu = '{int: 5, default: 0};\n"
      "    l0 = lv[0]; s1 = bs[1]; u1 = bu[1];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "l0"), 0u);
  EXPECT_EQ(RunAndGet(src, "s1"), 5u);
  EXPECT_EQ(RunAndGet(src, "u1"), 0u);
}

TEST(ArrayLiteralSim, ATypeKeyMatchesOnlyAnElementOfItsPackedBounds) {
  const char* src =
      "typedef logic [7:0] byte_t;\n"
      "module t;\n"
      "  logic [8:1] ra[2];\n"
      "  logic [8:1] ri[2] = '{byte_t: 8'h1, default: 8'h0};\n"
      "  logic [8:1] rm[2][2] = '{byte_t: 8'h1, default: 8'h0};\n"
      "  logic [7:0] rk[2][2] = '{byte_t: 8'h1, default: 8'h0};\n"
      "  int a1, i1, m11, k11;\n"
      "  initial begin\n"
      "    ra = '{byte_t: 8'h1, default: 8'h0};\n"
      "    a1 = ra[1]; i1 = ri[1]; m11 = rm[1][1]; k11 = rk[1][1];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a1"), 0u);
  EXPECT_EQ(RunAndGet(src, "i1"), 0u);
  EXPECT_EQ(RunAndGet(src, "m11"), 0u);
  EXPECT_EQ(RunAndGet(src, "k11"), 1u);
}

TEST(ArrayLiteralSim, ATypeKeyReachesTheMembersOfStructureElements) {
  const char* src =
      "typedef struct packed { int x, y; } s_t;\n"
      "module t;\n"
      "  s_t arr[2];\n"
      "  s_t ini[2] = '{int: 4};\n"
      "  int x0, y1, iy0;\n"
      "  initial begin\n"
      "    arr = '{int: 7};\n"
      "    x0 = arr[0].x; y1 = arr[1].y; iy0 = ini[0].y;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "x0"), 7u);
  EXPECT_EQ(RunAndGet(src, "y1"), 7u);
  EXPECT_EQ(RunAndGet(src, "iy0"), 4u);
}

TEST(ArrayLiteralSim, ABlockArrayTakesATypeKeyOfItsElementType) {
  const char* src =
      "typedef logic [7:0] byte_t;\n"
      "module t;\n"
      "  int i1, b0;\n"
      "  initial begin\n"
      "    int ia[2];\n"
      "    byte_t ba[2];\n"
      "    ia = '{int: 4};\n"
      "    ba = '{logic: 8'h1, default: 8'h9};\n"
      "    i1 = ia[1]; b0 = ba[0];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "i1"), 4u);
  EXPECT_EQ(RunAndGet(src, "b0"), 9u);
}

TEST(ArrayLiteralSim, AnUnpackedArrayItemFillsItsSubarrayElementForElement) {
  SimFixture f;
  auto out = RunCapture(
      "typedef int row_t [3];\n"
      "module t;\n"
      "  int a [2][3];\n"
      "  int b [2][3];\n"
      "  int c [2][3];\n"
      "  int d [2][3];\n"
      "  row_t r = '{1, 2, 3};\n"
      "  initial begin\n"
      "    a = '{default: row_t'{4, 5, 6}};\n"
      "    b = '{default: r};\n"
      "    c = '{0: r, default: row_t'{7, 8, 9}};\n"
      "    d = '{r, row_t'{default: 5}};\n"
      "    $display(\"%p %p\", a, b);\n"
      "    $display(\"%p %p\", c, d);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "'{'{4, 5, 6}, '{4, 5, 6}} '{'{1, 2, 3}, '{1, 2, 3}}\n"
            "'{'{1, 2, 3}, '{7, 8, 9}} '{'{1, 2, 3}, '{5, 5, 5}}\n");
}

TEST(ArrayLiteralSim, ASliceASubarraySelectAndAQueueFillTheirSubarrays) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int src [6];\n"
      "  int g [2][3];\n"
      "  int a [2][3];\n"
      "  int b [2][3];\n"
      "  int e [1:0][2:0];\n"
      "  int q [$];\n"
      "  initial begin\n"
      "    src = '{1, 2, 3, 4, 5, 6};\n"
      "    g = '{'{7, 8, 9}, '{10, 11, 12}};\n"
      "    q = {13, 14, 15};\n"
      "    a = '{src[0:2], src[3:5]};\n"
      "    b = '{g[1], q};\n"
      "    e = '{g[0], g[1]};\n"
      "    $display(\"%p %p\", a, b);\n"
      "    $display(\"%0d %0d %0d\", e[1][2], e[1][0], e[0][2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "'{'{1, 2, 3}, '{4, 5, 6}} '{'{10, 11, 12}, '{13, 14, 15}}\n"
            "7 9 10\n");
}

TEST(ArrayLiteralSim, AnElementSelectItemFillsEveryLeafOfItsSubarray) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int src [3];\n"
      "  int a [2][3];\n"
      "  initial begin\n"
      "    src = '{1, 2, 3};\n"
      "    a = '{default: src[1]};\n"
      "    $display(\"%p\", a);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "'{'{2, 2, 2}, '{2, 2, 2}}\n");
}

TEST(ArrayLiteralSim, AQueueItemOfTheWrongSizeIsARuntimeError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int q [$];\n"
      "  int a [2][3];\n"
      "  initial begin\n"
      "    q = {1, 2};\n"
      "    a = '{default: q};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the 64-bit value for a type or default key "
                            "cannot be cast to its 32-bit element",
                            6, "6.24.3"));
}

TEST(ArrayLiteralSim, ADeclarationsUnpackedArrayItemFillsItsSubarray) {
  SimFixture f;
  auto out = RunCapture(
      "typedef int row_t [3];\n"
      "module t;\n"
      "  row_t r = '{1, 2, 3};\n"
      "  int a [2][3] = '{default: row_t'{4, 5, 6}};\n"
      "  int b [2][3] = '{default: r};\n"
      "  int c [2][3] = '{0: r, default: row_t'{7, 8, 9}};\n"
      "  int d [2][3] = '{r, row_t'{default: 5}};\n"
      "  initial begin\n"
      "    $display(\"%p %p\", a, b);\n"
      "    $display(\"%p %p\", c, d);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "'{'{4, 5, 6}, '{4, 5, 6}} '{'{1, 2, 3}, '{1, 2, 3}}\n"
            "'{'{1, 2, 3}, '{7, 8, 9}} '{'{1, 2, 3}, '{5, 5, 5}}\n");
}

TEST(ArrayLiteralSim, ADeclarationsSliceAndSubarraySelectFillTheirSubarrays) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int src [6] = '{1, 2, 3, 4, 5, 6};\n"
      "  int g [2][3] = '{'{7, 8, 9}, '{10, 11, 12}};\n"
      "  int a [2][3] = '{src[0:2], src[3:5]};\n"
      "  int b [2][3] = '{g[1], g[0]};\n"
      "  int e [1:0][2:0] = '{g[0], g[1]};\n"
      "  int s [2][3] = '{default: src[1]};\n"
      "  initial begin\n"
      "    $display(\"%p %p %p\", a, b, s);\n"
      "    $display(\"%0d %0d %0d\", e[1][2], e[1][0], e[0][2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "'{'{1, 2, 3}, '{4, 5, 6}} '{'{10, 11, 12}, '{7, 8, 9}} "
            "'{'{2, 2, 2}, '{2, 2, 2}}\n"
            "7 9 10\n");
}

TEST(ArrayLiteralSim, ADeclarationsQueueItemOfTheWrongSizeIsAnError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int q [$];\n"
      "  int a [2][3] = '{default: q};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the 0-bit value for a type or default key "
                            "cannot be cast to its 32-bit element",
                            3, "6.24.3"));
}

TEST(ArrayLiteralSim, ADeclarationsPatternGivesRealElementsTheirValues) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  shortreal s [2] = '{1.0, 2.5};\n"
      "  shortreal i [2] = '{3, -2};\n"
      "  shortreal k [2] = '{1: 0.5, default: -4.0};\n"
      "  real r [2] = '{1.0, 2.5};\n"
      "  real j [2] = '{3, -2};\n"
      "  initial begin\n"
      "    $display(\"%0.1f %0.1f %0.1f %0.1f %0.1f %0.1f\",\n"
      "             s[0], s[1], i[0], i[1], k[0], k[1]);\n"
      "    $display(\"%0.1f %0.1f %0.1f %0.1f\", r[0], r[1], j[0], j[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "1.0 2.5 3.0 -2.0 -4.0 0.5\n"
            "1.0 2.5 3.0 -2.0\n");
}

TEST(ArrayLiteralSim, ADeclarationsPatternGivesShortrealLeavesTheirValues) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  shortreal m [2][2] = '{'{1.0, 2.5}, '{-4.0, 7}};\n"
      "  initial $display(\"%0.1f %0.1f %0.1f %0.1f\",\n"
      "                   m[0][0], m[0][1], m[1][0], m[1][1]);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1.0 2.5 -4.0 7.0\n");
}

constexpr std::string_view kKeyedElementArrays =
    "  typedef int pair_t [2];\n"
    "  int s = 6;\n"
    "  int row [3] = '{1, 2, 3};\n"
    "  int qv [$] = '{4, 5, 6};\n"
    "  int f [int][2] = '{1: '{1: 9, default: 2}, 2: '{default: 7},\n"
    "                     3: '{0: 1, 1: 3}, 4: {5, 6}};\n"
    "  int fd [int][1:0] = '{1: '{1: 9, default: 2}};\n"
    "  int fa [int][0:1] = '{1: '{1: 9, default: 2}};\n"
    "  int q [$][2] = '{'{1: 8, default: 0}};\n"
    "  int d [][2] = '{'{default: 4}};\n"
    "  int fdef [int][2] = '{default: pair_t'{1: 5, default: 0}};\n"
    "  int g [int][2][3] = '{1: '{0: '{1, 2, 3}, default: 4},\n"
    "                        2: '{0: {7, 8, 9}, default: s},\n"
    "                        3: '{0: qv, default: row}};\n";

std::string WithPrefix(std::string text, std::string_view prefix) {
  for (size_t at = text.find('@'); at != std::string::npos;
       at = text.find('@', at)) {
    text.replace(at, 1, prefix);
    at += prefix.size();
  }
  return text;
}

std::string KeyedElementReads(std::string_view prefix) {
  return WithPrefix(
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", @f[1][0], @f[1][1],\n"
      "        @f[2][1], @f[3][0], @f[3][1], @f[4][0], @f[4][1]);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", @fd[1][1], "
      "@fd[1][0],\n"
      "        @fa[1][1], @fa[1][0], @q[0][1], @q[0][0], @d[0][0], @d[0][1]);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", @fdef[9][1],\n"
      "        @fdef[9][0], @g[1][0][2], @g[1][1][0], @g[1][1][2], "
      "@g[2][0][0],\n"
      "        @g[2][1][1], @g[3][0][1], @g[3][1][2]);\n",
      prefix);
}

std::string KeyedElementAssigns(std::string_view prefix) {
  return WithPrefix(
      "    @f = '{9: '{0, 0}};\n"
      "    @f = '{1: '{1: 9, default: 2}, 2: '{default: 7}, 3: '{0: 1, 1: 3},\n"
      "           4: {5, 6}};\n"
      "    @fd = '{1: '{1: 9, default: 2}};\n"
      "    @fa = '{1: '{1: 9, default: 2}};\n"
      "    @q = '{'{1: 8, default: 0}};\n"
      "    @d = '{'{default: 4}};\n"
      "    @fdef = '{default: @pair_t'{1: 5, default: 0}};\n"
      "    @g = '{1: '{0: '{1, 2, 3}, default: 4}, 2: '{0: {7, 8, 9},\n"
      "           default: ms}, 3: '{0: mqv, default: mrow}};\n",
      prefix);
}

constexpr std::string_view kKeyedElementsPrinted =
    "2 9 7 1 3 5 6\n"
    "9 2 9 2 8 0 4 4\n"
    "5 0 3 4 4 7 6 5 3\n";

std::vector<std::string> KeyedElementPlaces(bool assigned) {
  auto body = [assigned](std::string_view prefix) {
    return "  int ms = 6;\n  int mrow [3] = '{1, 2, 3};\n"
           "  int mqv [$] = '{4, 5, 6};\n  initial begin\n" +
           (assigned ? KeyedElementAssigns(prefix) : std::string()) +
           KeyedElementReads(prefix) + "  end\n";
  };
  const std::string kDecls(kKeyedElementArrays);
  return {
      "module t;\n" + kDecls + body("") + "endmodule\n",
      "package pk;\n" + kDecls + "endpackage\nmodule t;\n" + body("pk::") +
          "endmodule\n",
      kDecls + "module t;\n" + body("") + "endmodule\n",
  };
}

TEST(KeyedElementArrayPattern, AnElementArrayWrittenWithKeysTakesEachElement) {
  for (bool assigned : {false, true}) {
    for (const std::string& src : KeyedElementPlaces(assigned)) {
      SimFixture f;
      EXPECT_EQ(RunCapture(src, f), kKeyedElementsPrinted) << src;
      EXPECT_FALSE(f.has_errors) << src;
    }
  }
}

struct TypeKeyedArray {
  std::string_view decl;
  std::string_view name;
  std::string_view pattern;
};

constexpr TypeKeyedArray kTypeKeyedArrays[] = {
    {"int f [int][2]", "f",
     "'{1: '{0: 1, int: 5}, 2: '{int: 5}, 3: '{int: 5, default: 0},\n"
     "    4: '{0: 2, word_t: 6}, 5: '{int: 5, word_t: 6},\n"
     "    6: '{byte: 5, default: 3}}"},
    {"word_t w [int][2]", "w", "'{1: '{1: 2, int: 7}}"},
    {"nib_t n [int][2]", "n",
     "'{1: '{0: 3, nib_t: 9}, 2: '{logic: 1, default: 4}}"},
    {"int q [$][2]", "q", "'{'{0: 1, int: 5}}"},
    {"int d [][2]", "d", "'{'{int: 5, default: 0}}"},
    {"int g [int][2][2]", "g",
     "'{1: '{0: '{1, 2}, int: 5}, 2: '{int: 8, default: 0}}"},
};

std::string TypeKeyedScope(bool assigned) {
  std::string decls =
      "  typedef int word_t;\n"
      "  typedef logic [3:0] nib_t;\n"
      "  parameter int P [int][2] = '{1: '{0: 1, int: 5}};\n";
  std::string refill = "  function automatic void refill();\n";
  for (const TypeKeyedArray& array : kTypeKeyedArrays) {
    decls += "  " + std::string(array.decl);
    if (!assigned) decls += " = " + std::string(array.pattern);
    decls += ";\n";
    if (assigned) {
      refill += "    " + std::string(array.name) + " = " +
                std::string(array.pattern) + ";\n";
    }
  }
  return decls + refill + "  endfunction\n";
}

std::string TypeKeyedReads(std::string_view prefix) {
  return WithPrefix(
      "  initial begin\n"
      "    @refill();\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\",\n"
      "        @f[1][0], @f[1][1], @f[2][0], @f[2][1], @f[3][0], @f[3][1],\n"
      "        @f[4][0], @f[4][1], @f[5][0], @f[5][1], @f[6][0], @f[6][1]);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", @w[1][0], @w[1][1],\n"
      "        @n[1][0], @n[1][1], @n[2][0], @n[2][1], @P[1][0], @P[1][1]);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", @q[0][0],\n"
      "        @q[0][1], @d[0][0], @d[0][1], @g[1][0][0], @g[1][0][1],\n"
      "        @g[1][1][0], @g[1][1][1], @g[2][0][0], @g[2][1][1]);\n"
      "  end\n",
      prefix);
}

TEST(KeyedElementArrayPattern, ATypeKeyFillsEachElementOfItsType) {
  for (bool assigned : {false, true}) {
    const std::string kScope = TypeKeyedScope(assigned);
    for (const std::string& src :
         {"module t;\n" + kScope + TypeKeyedReads("") + "endmodule\n",
          "package pk;\n" + kScope + "endpackage\nmodule t;\n" +
              TypeKeyedReads("pk::") + "endmodule\n",
          kScope + "module t;\n" + TypeKeyedReads("") + "endmodule\n"}) {
      SimFixture f;
      EXPECT_EQ(RunCapture(src, f),
                "1 5 5 5 5 5 2 6 6 6 3 3\n"
                "7 2 3 9 4 4 1 5\n"
                "1 5 5 5 1 2 5 5 8 8\n")
          << src;
      EXPECT_FALSE(f.has_errors) << src;
    }
  }
}

std::string QueueRowScope(bool assigned) {
  constexpr std::string_view kPattern = "'{'{'{0: 1, int: 5}}, '{'{int: 3}}}";
  if (assigned) {
    return std::format(
        "  int fq [2][$][2];\n"
        "  function automatic void refill();\n"
        "    fq = {};\n"
        "  endfunction\n",
        kPattern);
  }
  return std::format(
      "  int fq [2][$][2] = {};\n"
      "  function automatic void refill();\n"
      "  endfunction\n",
      kPattern);
}

std::string QueueRowReads(std::string_view prefix) {
  return WithPrefix(
      "  initial begin\n"
      "    @refill();\n"
      "    $display(\"%0d %0d %0d %0d\", @fq[0][0][0], @fq[0][0][1],\n"
      "        @fq[1][0][0], @fq[1][0][1]);\n"
      "  end\n",
      prefix);
}

TEST(KeyedElementArrayPattern,
     DISABLED_ATypeKeyFillsEachRowOfAFixedArrayOfQueues) {
  for (bool assigned : {false, true}) {
    const std::string kScope = QueueRowScope(assigned);
    for (const std::string& src :
         {"module t;\n" + kScope + QueueRowReads("") + "endmodule\n",
          "package pk;\n" + kScope + "endpackage\nmodule t;\n" +
              QueueRowReads("pk::") + "endmodule\n",
          kScope + "module t;\n" + QueueRowReads("") + "endmodule\n"}) {
      SimFixture f;
      EXPECT_EQ(RunCapture(src, f), "1 5 3 3\n") << src;
      EXPECT_FALSE(f.has_errors) << src;
    }
  }
}

TEST(KeyedElementArrayPattern, ATypeKeyFillsAFunctionsElementArrays) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef int word_t;\n"
      "  int mq [$][2] = '{'{0, 0}};\n"
      "  function automatic void locals();\n"
      "    int lq [$][2] = '{'{0: 1, int: 5}};\n"
      "    int ld [][2] = '{'{word_t: 5, default: 0}};\n"
      "    int aq [$][2];\n"
      "    int ad [][2];\n"
      "    aq = '{'{1: 3, int: 4}};\n"
      "    ad = '{'{0: 7, int: 8}};\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", lq[0][0], lq[0][1],\n"
      "             ld[0][0], ld[0][1], aq[0][0], aq[0][1], ad[0][0], "
      "ad[0][1]);\n"
      "  endfunction\n"
      "  function automatic void formal(input int fa [$][2]);\n"
      "    fa = '{'{1: 6, int: 2}};\n"
      "    $display(\"%0d %0d\", fa[0][0], fa[0][1]);\n"
      "  endfunction\n"
      "  initial begin\n"
      "    locals();\n"
      "    formal(mq);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 5 5 5 4 3 7 8\n2 6\n");
  EXPECT_FALSE(f.has_errors);
}

constexpr std::string_view kScopedKeyTypes =
    "package pk;\n"
    "  typedef int word_t;\n"
    "  typedef byte tiny_t;\n"
    "endpackage\n"
    "typedef int uword_t;\n"
    "class C;\n"
    "  typedef int cword_t;\n"
    "endclass\n";

constexpr TypeKeyedArray kScopedKeyArrays[] = {
    {"int a [2]", "a", "'{0: 1, pk::word_t: 5}"},
    {"int b [2]", "b", "'{1: 2, $unit::uword_t: 6}"},
    {"int c [2]", "c", "'{C::cword_t: 7}"},
    {"int m [2]", "m", "'{pk::tiny_t: 8, default: 3}"},
    {"int f [int][2]", "f", "'{1: '{0: 1, pk::word_t: 5}}"},
    {"int q [$][2]", "q", "'{'{1: 4, pk::word_t: 9}}"},
    {"int d [][2]", "d", "'{'{0: 2, pk::word_t: 3}}"},
};

std::string ScopedKeyModule(bool assigned) {
  std::string decls = "module t;\n  typedef byte uword_t;\n";
  std::string body = "  initial begin\n";
  for (const TypeKeyedArray& array : kScopedKeyArrays) {
    decls += "  " + std::string(array.decl);
    if (!assigned) decls += " = " + std::string(array.pattern);
    decls += ";\n";
    if (assigned) {
      body += "    " + std::string(array.name) + " = " +
              std::string(array.pattern) + ";\n";
    }
  }
  return std::string(kScopedKeyTypes) + decls + body +
         "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d"
         " %0d\",\n"
         "        a[0], a[1], b[0], b[1], c[0], c[1], m[0], m[1], f[1][0],\n"
         "        f[1][1], q[0][0], q[0][1], d[0][0], d[0][1]);\n"
         "  end\n"
         "endmodule\n";
}

TEST(KeyedElementArrayPattern, AScopedTypeKeyFillsTheElementsOfItsType) {
  for (bool assigned : {false, true}) {
    SimFixture f;
    const std::string kSrc = ScopedKeyModule(assigned);
    EXPECT_EQ(RunCapture(kSrc, f), "1 5 6 2 7 7 3 3 1 5 9 4 2 3\n") << kSrc;
    EXPECT_FALSE(f.has_errors) << kSrc;
  }
}

TEST(ArrayLiteralSim, ADeclarationsSliceOfTheWrongSizeIsAnError) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int src[6] = '{1, 2, 3, 4, 5, 6};\n"
      "  int a[2][3] = '{src[0:1], src[3:5]};\n"
      "  initial $display(\"%p\", a);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 3, "7.6"));
  EXPECT_EQ(out, "'{'{0, 0, 0}, '{4, 5, 6}}\n");
}

}  // namespace
