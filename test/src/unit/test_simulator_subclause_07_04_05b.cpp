#include <gtest/gtest.h>

#include <format>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_net_body_places.h"

using namespace delta;

namespace {

void ExpectPrintedWhereADynamicArrayIsBuilt(std::string_view body,
                                            std::string_view printed) {
  for (const NetBodyPlace& place : kNetBodyPlaces) {
    if (place.name == "loop generate block") continue;
    SCOPED_TRACE(place.name);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format("{}{}{}{}{}", place.head, place.open, body,
                                     place.close, place.tail),
                         f),
              printed);
  }
}

TEST(ArrayRowIndexing, AnIndexIntoARowOfADynamicArrayNamesItsDeclaredIndex) {
  ExpectPrintedWhereADynamicArrayIsBuilt(
      "  int e [][2:3][0:1];\n"
      "  int d [][1:0][0:2];\n"
      "  initial begin\n"
      "    automatic int i = 3;\n"
      "    e = new[1];\n"
      "    e[0][3][1] = 5;\n"
      "    e[0][2][0] = 6;\n"
      "    e[0][i][0] = 4;\n"
      "    d = new[1];\n"
      "    d[0][1][0] = 7;\n"
      "    $display(\"%0d %0d %0d\", e[0][3][1], e[0][2][0], e[0][i][0]);\n"
      "    $display(\"%p\", e);\n"
      "    $display(\"%p\", d);\n"
      "  end\n",
      "5 6 4\n'{'{'{6, 0}, '{4, 5}}}\n'{'{'{7, 0, 0}, '{0, 0, 0}}}\n");
}

TEST(ArrayRowIndexing,
     AnIndexIntoARowOfAQueueOrAssociativeArrayNamesItsDeclaredIndex) {
  ExpectPrintedInEveryNetBodyPlace(
      "",
      "  int q [$][2:3][0:1];\n"
      "  int a [int][2:3][0:1];\n"
      "  initial begin\n"
      "    q.push_back('{'{0, 0}, '{0, 0}});\n"
      "    q[0][3][1] = 8;\n"
      "    a[4][3][1] = 9;\n"
      "    a[4][2][0] = 1;\n"
      "    $display(\"%0d %0d %0d\", q[0][3][1], a[4][3][1], a[4][2][0]);\n"
      "  end\n",
      "8 9 1\n");
}

TEST(ArrayRowIndexing, AnIndexIntoANestedRowNamesEachLevelsDeclaredIndex) {
  ExpectPrintedWhereADynamicArrayIsBuilt(
      "  int n [][1:0][2:3][0:1];\n"
      "  initial begin\n"
      "    n = new[1];\n"
      "    n[0][0][3][1] = 6;\n"
      "    $display(\"%0d %p\", n[0][0][3][1], n);\n"
      "  end\n",
      "6 '{'{'{'{0, 0}, '{0, 0}}, '{'{0, 0}, '{0, 6}}}}\n");
}

TEST(ArrayMemberInvalidIndex,
     ReadsTheValueItsElementTypeGivesANonexistentEntry) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef enum {A, B} e2_t;\n"
          "typedef enum logic [1:0] {L0, L1} e4_t;\n"
          "typedef struct {int a; logic [3:0] b;} p_t;\n"
          "class K; endclass\n"
          "typedef struct {int v [4]; bit [3:0] w [2]; byte y [1:2];\n"
          "  logic [3:0] l [2]; e2_t e [2]; e4_t g [2]; real r [2];\n"
          "  shortreal s [2]; string t [2]; K h [2]; p_t ps [2];} r_t;\n"
          "package pk; r_t pv; endpackage\n"
          "module t;\n"
          "  class C; static r_t v; endclass\n"
          "  r_t m; r_t ma [2]; p_t q; int k = 9; logic [1:0] xi = 2'bx1;\n"
          "  initial begin\n"
          "    m.v[1] = 5; m.w[0] = 3; m.y[1] = 7; m.l[0] = 4'h9; m.e[0] = B;\n"
          "    m.g[0] = L1; m.r[0] = 1.5; m.s[0] = 2.5; m.t[0] = \"a\";\n"
          "    $display(\"%0d %0d %0d %0d %h %0d %h %0.1f %0.1f [%s] %0d\",\n"
          "             m.v[k], m.v[xi], m.w[2], m.y[3], m.l[5], m.e[k],\n"
          "             m.g[k], m.r[k], m.s[xi], m.t[4], m.h[k] == null);\n"
          "    q = m.ps[k];\n"
          "    $display(\"%0d %h\", q.a, q.b);\n"
          "    $display(\"%0d %0d %0d %h\", ma[1].v[k], pk::pv.v[k], "
          "C::v.v[xi], ma[0].l[k]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0 0 0 0 x 0 x 0.0 0.0 [] 1\n0 x\n0 0 0 x\n");
}

TEST(ArrayMemberInvalidIndex,
     AChandleAnEventAndAVirtualInterfaceElementReadNull) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface I; endinterface\n"
                       "typedef struct {chandle c [2]; event ev [2];\n"
                       "  virtual I vi [2]; int n;} h_t;\n"
                       "module t;\n"
                       "  I i0();\n"
                       "  h_t m; int k = 7;\n"
                       "  initial $display(\"%0d %0d %0d\", m.c[k] == null, "
                       "m.ev[k] == null, m.vi[k] == null);\n"
                       "endmodule\n",
                       f),
            "1 1 1\n");
}

TEST(ArrayMemberInvalidIndex,
     AnElementOfAnInPlaceEnumerationReadsItsBaseTypesValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct { enum {A, B} e [2]; enum logic [1:0] {C, D} "
                       "g [2];\n"
                       "           enum bit [1:0] {E, F} b [2]; } m;\n"
                       "  int k = 5;\n"
                       "  initial begin\n"
                       "    m.e[0] = B; m.g[0] = D; m.b[0] = F;\n"
                       "    $display(\"%0d %0d %0d %0d\", m.e[k], m.g[k], "
                       "m.b[k], m.e[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 x 0 1\n");
}

}  // namespace
