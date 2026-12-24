#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_net_body_places.h"
#include "helpers_reported_error.h"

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

TEST(ArrayMemberInvalidIndex,
     APackedStructureElementReadsZeroOnlyWhenEveryMemberIsTwoState) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "typedef struct packed {bit [3:0] a; bit [3:0] b;} p2_t;\n"
                "typedef struct packed {logic [3:0] a; bit [3:0] b;} p4_t;\n"
                "module t;\n"
                "  struct { p2_t c [2]; p4_t d [2];\n"
                "           struct packed {bit [1:0] x; byte y;} e [2];\n"
                "           struct packed {logic [3:0] x; int y;} g [2]; } m;\n"
                "  int k = 6;\n"
                "  initial begin\n"
                "    m.c[0] = 8'h12; m.d[0] = 8'h34; m.e[0] = 10'h3ff;\n"
                "    m.g[0] = 36'h5;\n"
                "    $display(\"%h %h %h %h %h %h\", m.c[k], m.d[k], m.e[k],\n"
                "             m.g[k], m.c[0], m.d[0]);\n"
                "  end\n"
                "endmodule\n",
                f),
            "00 xx 000 xxxxxxxxx 12 34\n");
}

std::string TableValueRow(std::string_view v) {
  return std::format(
      "    $display(\"%0d %0d %0d %0d %0d %0d %b %0d\", {0}.e == null,\n"
      "             {0}.ea[1] == null, {0}.h == null, {0}.v == null, {0}.a,\n"
      "             {0}.b, {0}.g, {0}.k);\n",
      v);
}

TEST(StructureElementInvalidIndex,
     EachHandleAndEnumerationMemberReadsItsTableValue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          std::string(
              "interface I; endinterface\n"
              "class C; endclass\n"
              "typedef enum bit [1:0] {E, F} be_t;\n"
              "typedef struct { event e; event ea [2]; C h; virtual I v;\n"
              "  enum {A, B} a; be_t b; enum logic [1:0] {G, H} g; int k; "
              "} s_t;\n"
              "typedef struct { s_t in; } n_t;\n"
              "module t;\n"
              "  I i0();\n"
              "  s_t sa [2], q [$], d [], r [4];\n"
              "  n_t na [2];\n"
              "  s_t t, tx, tq, td;\n"
              "  n_t tn;\n"
              "  int n = 5;\n"
              "  logic [31:0] kx = 'x;\n"
              "  initial begin\n"
              "    d = new[1];\n"
              "    t = sa[n]; tx = sa[kx]; tq = q[2]; td = d[3]; tn = na[n];\n"
              "    r[0] = sa[n];\n"
              "    -> r[0].e;\n") +
              TableValueRow("t") + TableValueRow("tx") + TableValueRow("tq") +
              TableValueRow("td") + TableValueRow("tn.in") +
              "    $display(\"%0d\", r[0].e == null);\n"
              "  end\n"
              "endmodule\n",
          f),
      "1 1 1 1 0 0 xx 0\n1 1 1 1 0 0 xx 0\n1 1 1 1 0 0 xx 0\n"
      "1 1 1 1 0 0 xx 0\n1 1 1 1 0 0 xx 0\n1\n");
}

TEST(StructureElementInvalidIndex,
     MembersOfAStructureDeclaredInAnyScopeReadTheirTableValues) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface I; endinterface\n"
          "package p;\n"
          "  typedef enum bit [1:0] {E, F} pe_t;\n"
          "  typedef struct { event e; virtual I v; enum {A, B} a; pe_t b;\n"
          "                   enum logic [1:0] {G, H} g; } ps_t;\n"
          "endpackage\n"
          "class K;\n"
          "  typedef enum bit [1:0] {KE, KF} ke_t;\n"
          "  typedef struct { event e; ke_t b; enum logic {KG, KH} g; } ks_t;\n"
          "endclass\n"
          "module t;\n"
          "  I i0();\n"
          "  typedef struct { event e; enum bit {MA, MB} b; } ms_t;\n"
          "  p::ps_t pa [2], pt;\n"
          "  K::ks_t ka [2], kt;\n"
          "  ms_t ma [2], mt;\n"
          "  int n = 5;\n"
          "  function automatic int local_read();\n"
          "    p::ps_t la [2], lt;\n"
          "    lt = la[n];\n"
          "    return lt.e == null && lt.b == 0 ? 1 : 0;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    pt = pa[n]; kt = ka[n]; mt = ma[n];\n"
          "    $display(\"%0d %0d %0d %0d %b\", pt.e == null, pt.v == null, "
          "pt.a,\n"
          "             pt.b, pt.g);\n"
          "    $display(\"%0d %0d %b %0d %0d %0d\", kt.e == null, kt.b, kt.g,\n"
          "             mt.e == null, mt.b, local_read());\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 0 0 xx\n1 0 x 1 0 1\n");
}

TEST(ParameterElementInvalidIndex,
     TwoStateElementsFoldToZeroInEveryScopeAndSizeADimension) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk;\n"
                 "  parameter int PA [2] = '{1, 2};\n"
                 "endpackage\n"
                 "parameter int UA [2] = '{3, 4};\n"
                 "module top;\n"
                 "  localparam logic X = 1'bx;\n"
                 "  typedef struct { int arr [3]; } s_t;\n"
                 "  parameter s_t P = '{arr: '{1, 2, 3}};\n"
                 "  parameter int M [2][3] = '{'{1, 2, 3}, '{4, 5, 6}};\n"
                 "  parameter int A [2] = '{5, 6};\n"
                 "  localparam int a = A[X] + A[2] + A['z];\n"
                 "  localparam int p = pk::PA[1'bx] + pk::PA[2];\n"
                 "  localparam int u = UA[1'bz] + UA[-1];\n"
                 "  localparam int s = P.arr[X] + P.arr[3];\n"
                 "  localparam int m = M[1'bx][1] + M[1][X] + M[2][0];\n"
                 "  logic [a + p + u + s + m + 3:0] w;\n"
                 "  initial $display(\"%0d %0d %0d %0d %0d %0d\", a, p, u, s, "
                 "m, $bits(w));\n"
                 "endmodule\n",
                 f),
      "0 0 0 0 0 4\n");
}

TEST(ParameterElementInvalidIndex, FourStateElementsReadXInTheModule) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  localparam logic X = 1'bx;\n"
                 "  typedef struct { logic [3:0] lar [2]; } s_t;\n"
                 "  parameter s_t P = '{lar: '{4'h5, 4'h6}};\n"
                 "  parameter logic [3:0] N [2][2] = '{'{4'h1, 4'h2}, '{4'h3, "
                 "4'h4}};\n"
                 "  parameter logic [3:0] L [2] = '{4'h7, 4'h8};\n"
                 "  localparam logic [3:0] l1 = L[5];\n"
                 "  localparam logic [3:0] l2 = L[X];\n"
                 "  localparam logic [3:0] l3 = P.lar[2];\n"
                 "  localparam logic [3:0] l4 = N[0][2];\n"
                 "  localparam logic [3:0] l5 = N[1'bz][0];\n"
                 "  initial $display(\"%b %b %b %b %b\", l1, l2, l3, l4, l5);\n"
                 "endmodule\n",
                 f),
      "xxxx xxxx xxxx xxxx xxxx\n");
}

TEST(ParameterElementInvalidIndex,
     FourStateElementsReadXInAPackageAndTheCompilationUnit) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  parameter logic [3:0] PL [2] = '{4'h1, 4'h2};\n"
                       "endpackage\n"
                       "parameter logic [3:0] UL [2] = '{4'h3, 4'h4};\n"
                       "module top;\n"
                       "  localparam logic [3:0] l1 = pk::PL[2];\n"
                       "  localparam logic [3:0] l2 = pk::PL[1'bx];\n"
                       "  localparam logic [3:0] l3 = UL[-1];\n"
                       "  localparam logic [3:0] l4 = UL[1'bz];\n"
                       "  initial $display(\"%b %b %b %b\", l1, l2, l3, l4);\n"
                       "endmodule\n",
                       f),
            "xxxx xxxx xxxx xxxx\n");
}

TEST(ParameterElementInvalidIndex, RealAndStringElementsFoldToTheirTableValue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package pk;\n"
          "  parameter real PR [2] = '{1.5, 2.5};\n"
          "  parameter string PS [2] = '{\"ab\", \"cd\"};\n"
          "endpackage\n"
          "module top;\n"
          "  localparam logic X = 1'bx;\n"
          "  parameter real R [2] = '{3.5, 4.5};\n"
          "  parameter string S [2] = '{\"ef\", \"gh\"};\n"
          "  localparam real r1 = R[2];\n"
          "  localparam real r2 = pk::PR[X] + pk::PR[-1];\n"
          "  localparam string s1 = S[1'bx];\n"
          "  localparam string s2 = pk::PS[2];\n"
          "  logic [$rtoi(r1 + r2) + 3:0] w;\n"
          "  logic [s1.len() + s2.len() + 3:0] v;\n"
          "  initial $display(\"%0.1f %0.1f [%s] [%s] %0d %0d\", r1, r2, s1, "
          "s2, $bits(w), $bits(v));\n"
          "endmodule\n",
          f),
      "0.0 0.0 [] [] 4 4\n");
}

TEST(ParameterElementInvalidIndex,
     AnIndexNamingAPackageOrCompilationUnitConstantFoldsByItsValue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk;\n"
                 "  localparam logic [1:0] PX = 2'bx1;\n"
                 "  localparam logic [1:0] PF = 2'b01;\n"
                 "  localparam bit [1:0] PB = 2'b01;\n"
                 "endpackage\n"
                 "parameter logic [1:0] UZ = 2'bz0;\n"
                 "parameter logic [1:0] UF = 2'b00;\n"
                 "module top;\n"
                 "  parameter int A [2] = '{5, 6};\n"
                 "  localparam int a = A[pk::PX] + A[UZ] + A[$unit::UZ];\n"
                 "  localparam int b = A[pk::PF] + A[pk::PB] + A[UF] + "
                 "A[$unit::UF];\n"
                 "  logic [a + 3:0] w;\n"
                 "  initial $display(\"%0d %0d %0d\", a, b, $bits(w));\n"
                 "endmodule\n",
                 f),
      "0 22 4\n");
}

TEST(ParameterElementInvalidIndex,
     AnElementOfADynamicQueueOrAssociativeParameterFoldsByWhatItHolds) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  parameter int D [] = '{1, 2, 3};\n"
                       "  parameter int Q [$] = '{4, 5};\n"
                       "  parameter int AS [string] = '{\"a\": 6, \"b\": 7};\n"
                       "  parameter int AI [int] = '{3: 8};\n"
                       "  localparam int h1 = D[1];\n"
                       "  localparam int h2 = Q[0];\n"
                       "  localparam int h3 = AS[\"b\"];\n"
                       "  localparam int h4 = AI[3];\n"
                       "  localparam int outside = D[3] + Q[2] + D[1'bx] + "
                       "Q['z] + 40;\n"
                       "  initial $display(\"%0d %0d %0d %0d %0d\", h1, h2, "
                       "h3, h4, outside);\n"
                       "endmodule\n",
                       f),
            "2 4 7 8 40\n");
  EXPECT_FALSE(f.has_errors);
}

constexpr std::string_view kArraysOfArrays =
    "  localparam int N = 2;\n"
    "  int d [][2] = '{'{1, 2}, '{3, 4}};\n"
    "  int q [$][$] = '{'{5}, '{6, 7}};\n"
    "  int s [string][$] = '{\"x\": '{8, 9}};\n"
    "  logic [3:0] f [int][1:0] = '{3: '{4'h1, 4'h2}};\n"
    "  int e [][N] = '{'{10, 11}};\n";

std::string ArraysOfArraysReads(std::string_view prefix) {
  return std::format(
      "  initial begin\n"
      "    {0}q[0].push_back(12);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", {0}d[1][0], {0}d[1][1],\n"
      "        {0}d.size(), {0}q[1][1], {0}q[0].size(), {0}q[0][1]);\n"
      "    $display(\"%0d %0d %0d %h %h %0d %0d\", {0}s[\"x\"][1],\n"
      "        {0}s[\"x\"].size(), {0}s.num(), {0}f[3][1], {0}f[3][0],\n"
      "        {0}e[0][1], {0}e.size());\n"
      "  end\n",
      prefix);
}

TEST(ArrayRowIndexing,
     APackagesOrTheUnitsArrayWhoseElementIsAnArrayHoldsEachElementsArray) {
  const std::string kPlaces[] = {
      std::format("package pk;\n{}endpackage\nmodule t;\n{}endmodule\n",
                  kArraysOfArrays, ArraysOfArraysReads("pk::")),
      std::format("package pk;\n{}endpackage\nmodule t;\n  import pk::*;\n"
                  "{}endmodule\n",
                  kArraysOfArrays, ArraysOfArraysReads("")),
      std::format("{}module t;\n{}endmodule\n", kArraysOfArrays,
                  ArraysOfArraysReads("")),
      std::format("module t;\n{}{}endmodule\n", kArraysOfArrays,
                  ArraysOfArraysReads("")),
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "3 4 2 7 2 12\n9 2 1 1 2 11 1\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

std::string ParamArrayOfArraysReads(std::string_view prefix) {
  return std::format(
      "  int v;\n"
      "  initial begin\n"
      "    v = {0}D[1][1];\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", v, {0}D.size(),\n"
      "        {0}Q[1][1], {0}Q[1].size(), {0}S[\"x\"][0], {0}A[3][1],\n"
      "        {0}A[9][0]);\n"
      "  end\n",
      prefix);
}

TEST(ArrayRowIndexing,
     APackagesOrTheUnitsParameterWhoseElementIsAnArrayIsReadByElement) {
  constexpr std::string_view kParams =
      "  typedef int pair_t [2];\n"
      "  parameter int D [][2] = '{'{1, 2}, '{3, 4}};\n"
      "  parameter int Q [$][$] = '{'{5}, '{6, 7}};\n"
      "  parameter int S [string][$] = '{\"x\": '{8, 9}};\n"
      "  parameter int A [int][2] = '{3: '{1, 2}, default: pair_t'{4, 5}};\n";
  const std::string kPlaces[] = {
      std::format("package pk;\n{}endpackage\nmodule t;\n{}endmodule\n",
                  kParams, ParamArrayOfArraysReads("pk::")),
      std::format("{}module t;\n{}endmodule\n", kParams,
                  ParamArrayOfArraysReads("")),
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "4 2 7 2 8 2 4\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(ArrayRowIndexing, AnElementOfAnotherInstancesArrayIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module n;\n"
                "  int m [2][3];\n"
                "  logic [3:0][7:0] v = '0;\n"
                "  bit [3:0][7:0] w [2];\n"
                "  string s [2] = '{\"abc\", \"def\"};\n"
                "  struct { int f; int g; } st [2][2];\n"
                "endmodule\n"
                "module t;\n"
                "  n u();\n"
                "  int i = 1;\n"
                "  initial begin\n"
                "    #1;\n"
                "    u.m[1][2] = 9; u.m[i][0] = 7; u.m[0][1] <= 8;\n"
                "    $root.t.u.m[0][2] = 3;\n"
                "    u.v[1][2] = 1'b1; u.v[2][7:4] = 4'hA; u.v[3][0] <= 1'b1;\n"
                "    u.w[1][3][2] = 1'b1; u.w[1][0][7:6] = 2'b11;\n"
                "    u.s[1][0] = \"x\";\n"
                "    u.st[1][0].f = 5;\n"
                "    #1;\n"
                "    $display(\"%0d %0d %0d %0d %0d\", u.m[1][2], u.m[1][0],\n"
                "        u.m[0][1], u.m[0][2], u.m[1][1]);\n"
                "    $display(\"%h %h %s\", u.v, u.w[1], u.s[1]);\n"
                "    $display(\"%0d %0d\", u.st[1][0].f, u.st[0][1].f);\n"
                "  end\n"
                "endmodule\n",
                f),
            "9 7 8 3 0\n01a00400 040000c0 xef\n5 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayRowIndexing, AWriteAtAnInvalidIndexBelowTheFirstDoesNothing) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package pk; int m [2][3] = '{'{1, 2, 3}, '{4, 5, 6}}; endpackage\n"
          "module n; int m [2][3]; endmodule\n"
          "module t;\n"
          "  int m [2][3] = '{'{1, 2, 3}, '{4, 5, 6}};\n"
          "  int c [2][2][2];\n"
          "  logic [7:0] w [1:2][3:1];\n"
          "  n u();\n"
          "  function automatic int own();\n"
          "    int a [2][2];\n"
          "    a[1][5] = 7; m[1][8] = 7;\n"
          "    return a[1][5] + m[1][8];\n"
          "  endfunction\n"
          "  initial begin\n"
          "    m[1][9] = 5; m[0][7] <= 5; c[1][0][2] = 5;\n"
          "    w[2][0] = 8'h55; w[1][0][3] = 1'b1; w[0][2] = 8'h55;\n"
          "    pk::m[1][9] = 5; u.m[1][3] = 5;\n"
          "    #1;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", m[1][9], m[0][7],\n"
          "        c[1][0][2], pk::m[1][9], u.m[1][3]);\n"
          "    $display(\"%h %h %h\", w[2][0], w[1][0], w[0][2]);\n"
          "    $display(\"%0d\", own());\n"
          "    $display(\"%0d %0d %0d %0d\", m[0][0], m[1][0], m[1][2],\n"
          "        pk::m[1][2]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0 0 0 0 0\nxx xx xx\n0\n1 4 6 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayMemberInvalidIndex, ARowReadAtAnInvalidIndexPrintsItsElementValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int m [2][3];\n"
                       "  int i;\n"
                       "  initial begin\n"
                       "    foreach (m[a, b]) m[a][b] = a * 3 + b + 1;\n"
                       "    i = 1;\n"
                       "    $display(\"%p\", m[i]);\n"
                       "    i = 5;\n"
                       "    $display(\"%p\", m[i]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{4, 5, 6}\n'{0, 0, 0}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayMemberInvalidIndex, ASliceWrittenAtAnInvalidPositionChangesNothing) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int a [0:3] = '{1, 2, 3, 4};\n"
                 "  int c [4] = '{1, 2, 3, 4};\n"
                 "  int b [2:5] = '{1, 2, 3, 4};\n"
                 "  int i, j;\n"
                 "  initial begin\n"
                 "    i = 8;\n"
                 "    j = 0;\n"
                 "    a[i +: 2] = '{7, 8};\n"
                 "    c[i +: 2] = {7, 8};\n"
                 "    b[j +: 2] = '{7, 8};\n"
                 "    $display(\"%0d %0d %0d %0d / %0d %0d %0d %0d\",\n"
                 "             a[0], a[1], a[2], a[3], c[0], c[1], c[2],\n"
                 "             c[3]);\n"
                 "    $display(\"%0d %0d %0d %0d\", b[2], b[3], b[4], b[5]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 2 3 4 / 1 2 3 4\n1 2 3 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayRowIndexing, AnUnknownIndexOfOneDimensionOfAnElementAssignment) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [7:0] a [2][2], b [2][2];\n"
                 "  logic ix = 1'bx;\n"
                 "  initial begin\n"
                 "    a = '{'{1, 2}, '{3, 4}};\n"
                 "    b = '{'{5, 6}, '{7, 8}};\n"
                 "    a[ix][0] = b[1][0];\n"
                 "    a[0][1] = b[ix][1];\n"
                 "    $display(\"%0d %b %0d %0d\", a[0][0], a[0][1], a[1][0],\n"
                 "             a[1][1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 xxxxxxxx 3 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayRowIndexing, ARowPastADynamicArraysEndLeavesTheArrayAsItWas) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int d [][2][3];\n"
                       "  int b [2][2][3] = '{default: 7};\n"
                       "  int i = 5;\n"
                       "  initial begin\n"
                       "    d = new[1];\n"
                       "    d[i][1] = b[1][0];\n"
                       "    $display(\"%0d %0d\", d.size(), d[0][1][0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.has_errors);
}

constexpr std::string_view kQueueElementTypes =
    "typedef logic [3:0] n_t; typedef bit [3:0] b_t;\n"
    "typedef enum logic [1:0] {L0, L1} e4_t; typedef enum {A, B} e2_t;\n"
    "typedef struct packed {logic [1:0] a; bit [1:0] b;} p4_t;\n"
    "typedef struct packed {bit [1:0] a; bit [1:0] b;} p2_t;\n";

TEST(QueueElementInvalidIndex,
     AMissingElementOfABlocksQueueReadsTheValueOfItsNamedType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::string(kQueueElementTypes) +
                     "module t;\n"
                     "  initial begin\n"
                     "    n_t n[$]; e4_t g[$]; p4_t q[$];\n"
                     "    b_t b[$]; e2_t e[$]; p2_t p[$];\n"
                     "    $display(\"%b %b %b\", n[0], g[0], q[0]);\n"
                     "    $display(\"%b %0d %b\", b[0], e[0], p[0]);\n"
                     "    n.push_back(5); b.push_back(6);\n"
                     "    $display(\"%b %b %b %b\", n[0], n[1], b[0], b[1]);\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "xxxx xx xxxx\n"
      "0000 0 0000\n"
      "0101 xxxx 0110 0000\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(QueueElementInvalidIndex,
     AMissingElementOfABlocksQueueReadsTheValueOfItsTypeWrittenInPlace) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::string(kQueueElementTypes) +
                     "module t;\n"
                     "  initial begin\n"
                     "    struct packed {logic [1:0] x; bit [1:0] y;} r[$];\n"
                     "    struct packed {bit [1:0] x; bit [1:0] y;} s[$];\n"
                     "    enum n_t {C, D} u[$];\n"
                     "    enum bit [3:0] {E, F} v[$];\n"
                     "    $display(\"%b %b %b %b\", r[0], u[0], s[0], v[0]);\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "xxxx xxxx 0000 0000\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(QueueElementInvalidIndex,
     AMissingElementOfASubroutinesQueueReadsTheValueOfItsNamedType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kQueueElementTypes) +
                           "module t;\n"
                           "  function automatic void f();\n"
                           "    n_t n[$]; b_t b[$];\n"
                           "    $display(\"%b %b\", n[2], b[2]);\n"
                           "  endfunction\n"
                           "  initial f();\n"
                           "endmodule\n",
                       f),
            "xxxx 0000\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(QueueElementInvalidIndex,
     AMissingElementOfAStructuresQueueReadsTheValueOfItsNamedType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          std::string(kQueueElementTypes) +
              "typedef struct {n_t n[$]; e4_t g[$]; p4_t q[]; b_t b[$]; e2_t "
              "e[$];\n"
              "                p2_t p[];} s_t;\n"
              "module t;\n"
              "  s_t v;\n"
              "  initial begin\n"
              "    $display(\"%b %b %b\", v.n[0], v.g[0], v.q[0]);\n"
              "    $display(\"%b %0d %b\", v.b[0], v.e[0], v.p[0]);\n"
              "    v.n.push_back(5); v.b.push_back(6);\n"
              "    v.q = new[1]; v.p = new[1];\n"
              "    $display(\"%b %b %b %b\", v.n[0], v.n[1], v.b[0], v.b[1]);\n"
              "    $display(\"%b %b %b %b\", v.q[0], v.q[1], v.p[0], v.p[1]);\n"
              "  end\n"
              "endmodule\n",
          f),
      "xxxx xx xxxx\n"
      "0000 0 0000\n"
      "0101 xxxx 0110 0000\n"
      "xxxx xxxx 0000 0000\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(QueueElementInvalidIndex,
     AMissingElementOfAQueueFormalReadsTheValueOfTheFormalsType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          std::string(kQueueElementTypes) +
              "module t;\n"
              "  int i[$] = '{1, 2};\n"
              "  n_t n[$] = '{1, 2};\n"
              "  function automatic void two(int a[$]);\n"
              "    $display(\"%0d %0d %0d\", a.size(), a[0], a[9]);\n"
              "  endfunction\n"
              "  function automatic void four(n_t a[$]);\n"
              "    $display(\"%0d %b %b\", a.size(), a[0], a[9]);\n"
              "  endfunction\n"
              "  initial begin\n"
              "    two(i); four(n);\n"
              "    two(i.find with (item > 1)); four(n.find with (item > 1));\n"
              "  end\n"
              "endmodule\n",
          f),
      "2 1 0\n"
      "2 0001 xxxx\n"
      "1 2 0\n"
      "1 0010 xxxx\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(WriteOnePastTheEnd, LeavesADynamicArrayAsItWasWhereverItStands) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p; int d []; endpackage\n"
          "module t;\n"
          "  typedef struct { int d []; } s_t;\n"
          "  class C; int dd [][]; int fd [2][]; int ad [int][]; endclass\n"
          "  int m [], dd [][], qd [$][], fd [2][], ad [int][];\n"
          "  s_t s;\n"
          "  C c = new;\n"
          "  function automatic int given(int a []);\n"
          "    a[a.size()] = 9; return a.size();\n"
          "  endfunction\n"
          "  function automatic int shared(ref int a []);\n"
          "    a[a.size()] = 9; return a.size();\n"
          "  endfunction\n"
          "  function automatic int nested(int a [][]);\n"
          "    a[0][2] = 9; return a[0].size();\n"
          "  endfunction\n"
          "  function automatic int owned();\n"
          "    int a [], b [][], g [int][];\n"
          "    a = new[2]; b = new[1]; b[0] = new[2]; g[4] = '{1, 2};\n"
          "    a[2] = 9; b[0][2] = 9; g[4][2] = 9;\n"
          "    return a.size() * 100 + b[0].size() * 10 + g[4].size();\n"
          "  endfunction\n"
          "  initial begin\n"
          "    m = new[2]; p::d = new[2]; s.d = new[2]; dd = new[1]; dd[0] = "
          "new[2];\n"
          "    qd = '{'{1, 2}}; fd[1] = new[2]; ad[5] = '{1, 2};\n"
          "    c.dd = new[1]; c.dd[0] = new[2]; c.fd[1] = new[2]; c.ad[5] = "
          "'{1, 2};\n"
          "    p::d[2] = 9; s.d[2] = 9; dd[0][2] = 9; qd[0][2] = 9; fd[1][2] = "
          "9;\n"
          "    ad[5][2] = 9; c.dd[0][2] = 9; c.fd[1][2] = 9; c.ad[5][2] = 9;\n"
          "    $display(\"%0d %0d %0d\", p::d.size(), s.d.size(), "
          "dd[0].size());\n"
          "    $display(\"%0d %0d %0d\", qd[0].size(), fd[1].size(), "
          "ad[5].size());\n"
          "    $display(\"%0d %0d %0d\", c.dd[0].size(), c.fd[1].size(), "
          "c.ad[5].size());\n"
          "    $display(\"%0d %0d %0d %0d\", given(m), shared(m), nested(dd), "
          "owned());\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 2 2\n"
      "2 2 2\n"
      "2 2 2\n"
      "2 2 2 222\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WriteOnePastTheEnd, AppendsToAQueueWhateverHoldsIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p; int q [$]; endpackage\n"
          "module t;\n"
          "  typedef struct { int q [$]; } s_t;\n"
          "  class C; int dq [][$]; int fq [2][$]; int aq [int][$]; endclass\n"
          "  int m [$], dq [][$], qq [$][$], fq [2][$], aq [int][$];\n"
          "  s_t s;\n"
          "  C c = new;\n"
          "  function automatic int given(int a [$]);\n"
          "    a[a.size()] = 9; return a.size();\n"
          "  endfunction\n"
          "  function automatic int nested(int a [][$]);\n"
          "    a[0][2] = 9; return a[0].size();\n"
          "  endfunction\n"
          "  function automatic int owned();\n"
          "    int a [$], b [][$], g [int][$];\n"
          "    a = '{1, 2}; b = new[1]; b[0] = '{1, 2}; g[4] = '{1, 2};\n"
          "    a[2] = 9; b[0][2] = 9; g[4][2] = 9;\n"
          "    return a.size() * 100 + b[0].size() * 10 + g[4].size();\n"
          "  endfunction\n"
          "  initial begin\n"
          "    m = '{1, 2}; p::q = '{1, 2}; s.q = '{1, 2}; dq = new[1]; dq[0] "
          "= '{1, 2};\n"
          "    qq = '{'{1, 2}}; fq[1] = '{1, 2}; aq[5] = '{1, 2};\n"
          "    c.dq = new[1]; c.dq[0] = '{1, 2}; c.fq[1] = '{1, 2}; c.aq[5] = "
          "'{1, 2};\n"
          "    $display(\"%0d %0d %0d\", given(m), nested(dq), owned());\n"
          "    p::q[2] = 9; s.q[2] = 9; dq[0][2] = 9; qq[0][2] = 9; fq[1][2] = "
          "9;\n"
          "    aq[5][2] = 9; c.dq[0][2] = 9; c.fq[1][2] = 9; c.aq[5][2] = 9;\n"
          "    $display(\"%0d %0d %0d\", p::q.size(), s.q.size(), "
          "dq[0].size());\n"
          "    $display(\"%0d %0d %0d\", qq[0].size(), fq[1].size(), "
          "aq[5].size());\n"
          "    $display(\"%0d %0d %0d\", c.dq[0].size(), c.fq[1].size(), "
          "c.aq[5].size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "3 3 333\n"
      "3 3 3\n"
      "3 3 3\n"
      "3 3 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WriteOnePastTheEnd, LeavesAFixedRowOfAVariableSizeArrayAsItWas) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C; int q [$][2]; endclass\n"
                 "  int q [$][2] = '{'{1, 2}};\n"
                 "  int d [][2] = '{'{1, 2}};\n"
                 "  int a [int][2];\n"
                 "  int i = 2;\n"
                 "  C c = new;\n"
                 "  initial begin\n"
                 "    a[5] = '{1, 2}; c.q = '{'{1, 2}};\n"
                 "    q[0][i] = 9; d[0][i] = 9; a[5][i] = 9; c.q[0][i] = 9;\n"
                 "    $display(\"%0d %0d\", q[0].sum(), d[0].sum());\n"
                 "    $display(\"%0d %0d\", a[5].sum(), c.q[0].sum());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3 3\n3 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WriteOnePastTheEnd, AnIgnoredWriteWarnsUnderTheRuleOfItsArray) {
  const std::string kSrc =
      "module t;\n"
      "  int d [], q [$];\n"
      "  integer x;\n"
      "  initial begin\n"
      "    d = new[2];\n"
      "    d[2] = 9;\n"
      "    d[x] = 9;\n"
      "    q[5] = 9;\n"
      "    q[x] = 9;\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  RunCapture(kSrc, f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(
      ReportedWarning(diags, "array write index out of bounds", 6, "7.4.5"));
  EXPECT_TRUE(
      ReportedWarning(diags, "array write index contains x/z", 7, "7.4.5"));
  EXPECT_TRUE(
      ReportedWarning(diags, "queue write index out of bounds", 8, "7.10.1"));
  EXPECT_TRUE(
      ReportedWarning(diags, "queue write index contains x/z", 9, "7.10.1"));
}

}  // namespace
