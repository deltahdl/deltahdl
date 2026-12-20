#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

namespace {

TEST(ObjectPropertySim, AnAssociativePropertyHoldsArrayElementsThroughAHandle) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int a_t [2];\n"
          "  typedef a_t b_t;\n"
          "  class C;\n"
          "    int af [int][2];\n"
          "    logic [3:0] lf [string][1:0];\n"
          "    int aq [string][$];\n"
          "    int ad [int][];\n"
          "    int ai [int][string];\n"
          "    a_t at [int];\n"
          "    b_t bt [int];\n"
          "    int am [int][2][3];\n"
          "  endclass\n"
          "  C h;\n"
          "  int maf [int][2];\n"
          "  int maq [string][$];\n"
          "  int mai [int][string];\n"
          "  a_t mat [int];\n"
          "  initial begin\n"
          "    h = new;\n"
          "    h.af[3][1] = 6; h.af[4] = '{7, 8};\n"
          "    h.lf[\"a\"][1] = 4'h3;\n"
          "    h.aq[\"x\"].push_back(7); h.aq[\"x\"].push_back(8);\n"
          "    h.ad[2] = new[3]; h.ad[2][1] = 5;\n"
          "    h.ai[1][\"k\"] = 4; h.ai[1][\"j\"] = 2; h.ai[2][\"k\"] = 1;\n"
          "    h.at[4] = '{6, 7}; h.bt[1] = '{2, 3}; h.am[0][1][2] = 9;\n"
          "    maf[3][1] = 6; maq[\"x\"].push_back(8); mai[1][\"k\"] = 4;\n"
          "    mat[4] = '{6, 7};\n"
          "    $display(\"%0d %0d %0d %0d %0d %h\", h.af.num(), h.af[3][0], "
          "h.af[3][1], h.af[4][0], h.af[4][1], h.lf[\"a\"][1]);\n"
          "    $display(\"%0d %0d %0d %0d\", h.aq[\"x\"].size(), "
          "h.aq[\"x\"][1], h.ad[2].size(), h.ad[2][1]);\n"
          "    $display(\"%0d %0d %0d %0d\", h.ai[1][\"k\"], h.ai[1][\"j\"], "
          "h.ai.num(), h.ai[1].num());\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", h.at[4][0], h.at[4][1], "
          "h.bt[1][0], h.bt[1][1], h.am[0][1][2], h.am[0][0][2]);\n"
          "    $display(\"%0d %0d %0d %0d\", maf[3][1], maq[\"x\"][0], "
          "mai[1][\"k\"], mat[4][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 0 6 7 8 3\n2 8 3 5\n4 2 2 2\n6 7 2 3 9 0\n6 8 4 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, AnAssociativePropertyHoldsArrayElementsInAMethod) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int a_t [2];\n"
                 "  class C;\n"
                 "    int af [int][2];\n"
                 "    int aq [string][$];\n"
                 "    int ai [int][string];\n"
                 "    a_t at [int];\n"
                 "    static int sf [int][2];\n"
                 "    static int sq [string][$];\n"
                 "    static int si [int][string];\n"
                 "    function void fill();\n"
                 "      af[9] = '{5, 6}; aq[\"m\"].push_back(3);\n"
                 "      ai[2][\"q\"] = 8; at[1] = '{4, 1}; sf[0] = '{1, 2};\n"
                 "    endfunction\n"
                 "    function int read();\n"
                 "      return af[9][1] * 10000 + aq[\"m\"][0] * 1000 +\n"
                 "             ai[2][\"q\"] * 100 + at[1][0] * 10 + sf[0][1];\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  C h, g;\n"
                 "  initial begin\n"
                 "    h = new; g = new;\n"
                 "    h.fill();\n"
                 "    C::sq[\"s\"].push_back(7); C::si[5][\"t\"] = 9;\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", h.read(), "
                 "g.sf[0][0], g.sq[\"s\"][0], h.si[5][\"t\"], C::sf.num(), "
                 "g.af.num());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "63842 1 7 9 1 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, AShallowCopyTakesTheElementsOfAnAssociativeProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int si_t [string];\n"
          "  typedef int qi_t [$];\n"
          "  class C;\n"
          "    int af [int][2];\n"
          "    int aq [string][$];\n"
          "    int ai [int][string];\n"
          "    int as [string][int];\n"
          "  endclass\n"
          "  C h, k;\n"
          "  initial begin\n"
          "    h = new;\n"
          "    h.af[3] = '{1, 6};\n"
          "    h.aq = '{\"x\": '{7, 8}, default: qi_t'{5, 6}};\n"
          "    h.ai = '{1: '{\"k\": 4}, default: si_t'{\"z\": 9}};\n"
          "    h.as[\"p\"][3] = 12;\n"
          "    k = new h;\n"
          "    h.as[\"p\"][3] = 1;\n"
          "    h.af[3][1] = 99; h.aq[\"x\"].push_back(9); h.ai[1][\"k\"] = 5;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", k.af[3][0], k.af[3][1], "
          "k.aq[\"x\"].size(), k.aq[\"x\"][1], k.ai[1][\"k\"]);\n"
          "    $display(\"%0d %0d %0d %0d\", k.aq[\"w\"][1], k.ai[7][\"z\"], "
          "k.aq.num(), k.ai.num());\n"
          "    $display(\"%0d %0d %0d %0d %0d\", h.af[3][1], "
          "h.aq[\"x\"].size(), h.ai[1][\"k\"], k.as[\"p\"][3], "
          "h.as[\"p\"][3]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 6 2 8 4\n6 9 1 1\n99 3 5 12 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, EnumNameThroughAHandleHeldAnywhere) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class P;\n"
          "    typedef enum logic [2:0] {LO = 1, HI = 5} e_t;\n"
          "  endclass\n"
          "  class S;\n"
          "    static P h;\n"
          "  endclass\n"
          "  typedef struct { P h; int n; } s_t;\n"
          "  P p = new;\n"
          "  P qu[$];\n"
          "  P dy[];\n"
          "  P aa[string];\n"
          "  s_t st;\n"
          "  function automatic P mk();\n"
          "    return p;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    S::h = p; st.h = p;\n"
          "    qu.push_back(p); dy = new[2]; dy[1] = p; aa[\"k\"] = p;\n"
          "    $display(\"%b %b %b\", S::h.HI, st.h.HI, mk().HI);\n"
          "    $display(\"%b %b %b\", qu[0].HI, dy[1].HI, aa[\"k\"].HI);\n"
          "  end\n"
          "endmodule\n",
          f),
      "101 101 101\n101 101 101\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, EnumNameThroughANullHandle) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class P;\n"
                 "    typedef enum logic [2:0] {LO = 1, HI = 5} e_t;\n"
                 "  endclass\n"
                 "  class Q;\n"
                 "    P peer;\n"
                 "    function void show();\n"
                 "      $display(\"%b %b\", peer.HI, this.peer.HI);\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  P p;\n"
                 "  Q q = new;\n"
                 "  function automatic P none();\n"
                 "    return null;\n"
                 "  endfunction\n"
                 "  initial begin\n"
                 "    $display(\"%b %b %b\", p.HI, q.peer.HI, none().HI);\n"
                 "    q.show();\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "101 101 101\n101 101\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
