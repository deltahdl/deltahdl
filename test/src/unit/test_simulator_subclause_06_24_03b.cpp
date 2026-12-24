#include <gtest/gtest.h>

#include <cstdint>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(BitStreamCastSim, CastFillsEveryUnpackedArrayTargetLeftToRight) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int a2_t [2];\n"
                 "  typedef int m_t [2][2];\n"
                 "  typedef bit [7:0] b2_t [2];\n"
                 "  typedef string s2_t [2];\n"
                 "  typedef int xq_t [2][$];\n"
                 "  typedef int d_t [];\n"
                 "  class C;\n"
                 "    int ca [2];\n"
                 "    static int sa [2];\n"
                 "    int cd [];\n"
                 "    int cm [2][2];\n"
                 "  endclass\n"
                 "  C c;\n"
                 "  bit [63:0] y = {32'd1, 32'd2};\n"
                 "  int a [2];\n"
                 "  int m [2][2];\n"
                 "  bit [7:0] ba [2];\n"
                 "  string st [2];\n"
                 "  int x [2][$];\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    a = a2_t'(y); m = m_t'({y, y});\n"
                 "    m[1] = a2_t'(64'h0000000900000000);\n"
                 "    ba = b2_t'(16'hx1); st = s2_t'(16'h4142);\n"
                 "    x = xq_t'({y, 32'd3});\n"
                 "    c.ca = a2_t'(64'h0000000300000004); C::sa = a2_t'(y);\n"
                 "    c.cd = d_t'(y); c.cm = m_t'({y, y});\n"
                 "    $display(\"%0d %0d %0d %0d %0d %h %h\", a[0], a[1], "
                 "m[0][1], m[1][0], m[1][1], ba[0], ba[1]);\n"
                 "    $display(\"[%s] [%s] %0d %0d %0d\", st[0], st[1], "
                 "x[0].size(), x[1].size(), x[0][2]);\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", c.ca[0], "
                 "c.ca[1], C::sa[1], c.cd.size(), c.cd[1], c.cm[1][0], "
                 "c.cm[1][1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 2 2 9 0 00 01\n[AB] [] 3 0 3\n3 4 2 2 2 1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BitStreamCastSim, CastFillsEachElementOfAVariableSizeArrayLeftToRight) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef bit [3:0] N;\n"
                 "  typedef N Row [1:3];\n"
                 "  typedef N Mat [0:1][0:1];\n"
                 "  typedef N NQ [$];\n"
                 "  class K;\n"
                 "    Row cq [$];\n"
                 "  endclass\n"
                 "  K k;\n"
                 "  Row q [$];\n"
                 "  Row d [];\n"
                 "  Row r;\n"
                 "  Mat m [$];\n"
                 "  N qq [$][$];\n"
                 "  int v = 32'h1234_5678;\n"
                 "  shortint s = 16'hABCD;\n"
                 "  initial begin\n"
                 "    q.push_back(Row'(12'h123));\n"
                 "    q.push_front(Row'(12'h456));\n"
                 "    q.insert(1, Row'(12'h789));\n"
                 "    $display(\"%0d %h %h %h %h %h\", q.size(), q[0][1], "
                 "q[0][3], q[1][2], q[2][1], q[2][3]);\n"
                 "    q[2] = Row'(12'hABC);\n"
                 "    $display(\"%h %h\", q[2][1], q[2][3]);\n"
                 "    q = {Row'(12'hDEF), q[0]};\n"
                 "    $display(\"%0d %h %h\", q.size(), q[0][1], q[1][3]);\n"
                 "    r = q.pop_back();\n"
                 "    $display(\"%h %h %0d\", r[1], r[3], q.size());\n"
                 "    d = new[2]; d[1] = Row'(12'h321);\n"
                 "    m.push_back(Mat'(s));\n"
                 "    $display(\"%h %h %h %h %h %h\", d[1][1], d[1][3], "
                 "m[0][0][0], m[0][0][1], m[0][1][0], m[0][1][1]);\n"
                 "    qq.push_back(NQ'(v));\n"
                 "    k = new; k.cq.push_back(Row'(12'hFE1));\n"
                 "    $display(\"%0d %h %h %h %h\", qq[0].size(), qq[0][0], "
                 "qq[0][7], k.cq[0][1], k.cq[0][3]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3 4 6 8 1 3\na c\n2 d 6\n4 6 1\n3 1 a b c d\n8 1 8 f 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BitStreamCastSim, CastInitializesAndDrivesAnUnpackedArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  typedef int a2_t [2];\n"
                "  typedef int m_t [2][2];\n"
                "  typedef logic [7:0] w2_t [2];\n"
                "  bit [63:0] y;\n"
                "  int di [2] = a2_t'(64'h0000000100000002);\n"
                "  int dm [2][2] = m_t'({64'h0000000100000002, "
                "64'h0000000300000004});\n"
                "  class C;\n"
                "    int ca [2] = a2_t'(64'h0000000300000004);\n"
                "    static int sa [2] = a2_t'(64'h0000000500000006);\n"
                "  endclass\n"
                "  C c;\n"
                "  int va [2];\n"
                "  assign va = a2_t'(y);\n"
                "  wire [7:0] wa [2];\n"
                "  assign wa = w2_t'(16'h1234);\n"
                "  initial begin\n"
                "    c = new; y = {32'd7, 32'd8};\n"
                "    #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", di[0], "
                "di[1], dm[1][0], dm[1][1], c.ca[0], c.ca[1], C::sa[0], "
                "C::sa[1]);\n"
                "    $display(\"%0d %0d %h %h\", va[0], va[1], wa[0], wa[1]);\n"
                "  end\n"
                "endmodule\n",
                f),
            "1 2 3 4 3 4 5 6\n7 8 12 34\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BitStreamCastSim, CastOfAnotherSizeIntoAnUnpackedArrayIsAnError) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef int a2_t [2];\n"
      "  typedef int xq_t [2][$];\n"
      "  typedef int d_t [];\n"
      "  typedef logic [7:0] w2_t [2];\n"
      "  class C; int cd []; endclass\n"
      "  C c;\n"
      "  int q [$] = {1, 2, 3};\n"
      "  byte b [$] = {1, 2, 3, 4, 5};\n"
      "  logic [7:0] lq [$] = {8'h1, 8'h2, 8'h3};\n"
      "  int a [2];\n"
      "  int x [2][$];\n"
      "  wire [7:0] wa [2];\n"
      "  assign wa = w2_t'(lq);\n"
      "  initial begin\n"
      "    c = new;\n"
      "    a = a2_t'(q);\n"
      "    x = xq_t'(b);\n"
      "    c.cd = d_t'(b);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "the source streams 24 bits, where the type holds 16", 14, "6.24.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "the source streams 96 bits, where the type holds 64", 17, "6.24.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "the 40-bit source is no whole number of its 32-bit elements", 18,
      "6.24.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "the 40-bit source is no whole number of its 32-bit elements", 19,
      "6.24.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(BitStreamCastSim, CastOfNoWholeNumberOfRowsIntoAQueueOfRowsIsAnError) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef int q2_t [$][2];\n"
      "  int s [$] = {1, 2, 3};\n"
      "  byte b [$] = {1, 2, 3, 4, 5, 6, 7, 8, 9};\n"
      "  int q [$][2];\n"
      "  int r [$][2];\n"
      "  initial begin\n"
      "    q = q2_t'(s);\n"
      "    r = q2_t'(b);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "the 96-bit source is no whole number of its 64-bit elements", 8,
      "6.24.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "the 72-bit source is no whole number of its 64-bit elements", 9,
      "6.24.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(BitStreamCastSim, CastOfWholeRowsIntoAQueueOfRowsFillsEachRow) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int q2_t [$][2];\n"
                 "  int s [$] = {1, 2, 3, 4};\n"
                 "  int q [$][2];\n"
                 "  initial begin\n"
                 "    q = q2_t'(s);\n"
                 "    $display(\"%0d %0d %0d %0d %0d\", q.size(), q[0][0],"
                 " q[0][1], q[1][0], q[1][1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 1 2 3 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BitStreamCastSim, CastOfAnAssignmentCompatibleArrayCopiesItsElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int xq_t [2][$];\n"
                 "  typedef string s2_t [2];\n"
                 "  int x [2][$];\n"
                 "  int x2 [2][$];\n"
                 "  string st [2] = '{\"ab\", \"c\"};\n"
                 "  string st2 [2];\n"
                 "  int a [2] = '{1, 2};\n"
                 "  int b [2];\n"
                 "  int a3 [3] = '{4, 5, 6};\n"
                 "  int x3 [2][$];\n"
                 "  initial begin\n"
                 "    x[0] = {1, 2}; x[1] = {3};\n"
                 "    x2 = xq_t'(x); st2 = s2_t'(st); b = const'(a);\n"
                 "    x3 = xq_t'(a3);\n"
                 "    $display(\"%0d %0d %0d [%s] [%s] %0d %0d %0d %0d %0d\", "
                 "x2[0].size(), x2[1].size(), x2[1][0], st2[0], st2[1], "
                 "b[0], b[1], x3[0].size(), x3[0][2], x3[1].size());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 1 3 [ab] [c] 1 2 3 6 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BitStreamCastSim, CastOrStreamInitializesAnArrayOfQueues) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int xq_t [2][$];\n"
                 "  int x [2][$] = {>>{96'h000000010000000200000003}};\n"
                 "  int xc [2][$] = xq_t'(96'h000000040000000500000006);\n"
                 "  initial $display(\"%0d %0d %0d %0d %0d\", x[0].size(), "
                 "x[0][2], x[1].size(), xc[0].size(), xc[0][1]);\n"
                 "endmodule\n",
                 f),
      "3 3 0 3 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BitStreamCastSim, CastOfAnArrayToStringsCopiesOnlyACompatibleOne) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module U;\n"
                       "  string sb [2];\n"
                       "  initial begin sb[0] = \"ab\"; sb[1] = \"c\"; end\n"
                       "endmodule\n"
                       "module t;\n"
                       "  typedef string s2_t [2];\n"
                       "  string st [2], sc [3];\n"
                       "  byte b [2];\n"
                       "  U u();\n"
                       "  initial begin\n"
                       "    sc[0] = \"d\"; sc[1] = \"e\"; sc[2] = \"f\";\n"
                       "    b[0] = 8'h67; b[1] = 8'h68;\n"
                       "    #1 st = s2_t'(u.sb);\n"
                       "    $display(\"[%s] [%s]\", st[0], st[1]);\n"
                       "    st = s2_t'(sc);\n"
                       "    $display(\"[%s] [%s]\", st[0], st[1]);\n"
                       "    st = s2_t'(b);\n"
                       "    $display(\"[%s] [%s]\", st[0], st[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "[ab] [c]\n"
            "[def] []\n"
            "[gh] []\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BitStreamCastSim, AssociativeArrayIsPackedInIndexOrderHoweverIndexed) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef byte bq_t[$];\n"
          "  byte k[string];\n"
          "  byte none[int];\n"
          "  string s[int];\n"
          "  shortint r;\n"
          "  bq_t q, e;\n"
          "  function automatic void touch(ref string x); endfunction\n"
          "  initial begin\n"
          "    k[\"b\"] = 8'h34;\n"
          "    k[\"a\"] = 8'h12;\n"
          "    r = shortint'(k);\n"
          "    e = bq_t'(none);\n"
          "    s[1] = \"AB\";\n"
          "    touch(s[0]);\n"
          "    q = bq_t'(s);\n"
          "    $display(\"%h %0d %0d %c%c\", r, e.size(), q.size(), q[0],\n"
          "             q[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1234 0 2 AB\n");
}

TEST(BitStreamCastSim, CastFillsEachElementOfAStructuresArrayMember) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int a2_t [2];\n"
                 "  typedef string s2_t [2];\n"
                 "  typedef bit [3:0] n2_t [2];\n"
                 "  typedef logic [3:0] l2_t [2];\n"
                 "  typedef struct {\n"
                 "    int n; int v [2]; int m [2][2]; string t [2];\n"
                 "    bit [3:0] b [2]; logic [3:0] l [2]; real r [2];\n"
                 "  } s_t;\n"
                 "  typedef struct { int n; int v [2]; } p_t;\n"
                 "  s_t s, nb;\n"
                 "  p_t p, ca;\n"
                 "  bit [63:0] y = {32'd1, 32'd2};\n"
                 "  int w [2] = '{8, 9};\n"
                 "  string from [2] = '{\"a\", \"longer than eight\"};\n"
                 "  string one = \"one\";\n"
                 "  byte by [2] = '{8'h67, 8'h68};\n"
                 "  logic [3:0] lx [2] = '{4'bx, 4'h6};\n"
                 "  real ra [2] = '{1.5, -2.25};\n"
                 "  logic c = 1;\n"
                 "  assign ca.v = a2_t'(y);\n"
                 "  initial begin\n"
                 "    s.v = a2_t'(y); s.m[1] = a2_t'({32'd3, 32'd4});\n"
                 "    nb.v <= a2_t'(y); p = '{7, a2_t'(y)};\n"
                 "    s.b = n2_t'(8'hx5);\n"
                 "    #1 $display(\"%0d %0d %0d %0d %0d %0d\", s.v[0], s.v[1], "
                 "s.m[1][0], s.m[1][1], nb.v[0], nb.v[1]);\n"
                 "    $display(\"%0d %0d %0d %0d %0d %h %h\", p.n, p.v[0], "
                 "p.v[1], ca.v[0], ca.v[1], s.b[0], s.b[1]);\n"
                 "    s.v = c ? a2_t'({32'd5, 32'd6}) : w;\n"
                 "    $display(\"%0d %0d\", s.v[0], s.v[1]);\n"
                 "    s.t = s2_t'(16'h4142);\n"
                 "    $display(\"[%s] [%s]\", s.t[0], s.t[1]);\n"
                 "    s.t = s2_t'(from);\n"
                 "    $display(\"[%s] [%s]\", s.t[0], s.t[1]);\n"
                 "    s.t = s2_t'(one);\n"
                 "    $display(\"[%s] [%s]\", s.t[0], s.t[1]);\n"
                 "    nb.t = from; s.t = s2_t'(nb.t);\n"
                 "    $display(\"[%s] [%s]\", s.t[0], s.t[1]);\n"
                 "    s.t = s2_t'(by);\n"
                 "    $display(\"[%s] [%s]\", s.t[0], s.t[1]);\n"
                 "    s.b = n2_t'(lx); s.l = l2_t'(8'hx7);\n"
                 "    s.r = const'(ra);\n"
                 "    $display(\"%h %h %h %h %h %g %g\", s.b[0], s.b[1], "
                 "s.l[0], s.l[1], lx[0], s.r[0], s.r[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 2 3 4 1 2\n7 1 2 1 2 0 5\n5 6\n"
      "[AB] []\n[a] [longer than eight]\n[one] []\n"
      "[a] [longer than eight]\n[gh] []\n0 6 x 7 x 1.5 -2.25\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BitStreamCastSim, CastOfAnotherSizeLeavesAStructuresArrayMember) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int a2_t [2];\n"
                       "  typedef string s2_t [2];\n"
                       "  struct { int v [2]; string t [2]; } s;\n"
                       "  int q [$] = {1, 2, 3}, w [2] = '{8, 9};\n"
                       "  bit b [$] = {1, 0, 1};\n"
                       "  logic x;\n"
                       "  initial begin\n"
                       "    s.v = w; s.t[0] = \"kept\";\n"
                       "    s.v = a2_t'(q);\n"
                       "    s.t = s2_t'(b);\n"
                       "    s.v = x ? a2_t'(q) : w;\n"
                       "    s.v = x ? w : a2_t'(q);\n"
                       "    $display(\"%0d %0d %s\", s.v[0], s.v[1], s.t[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "8 9 kept\n");
  for (uint32_t line : {10u, 12u, 13u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "the source streams 96 bits, where the type holds 64", line, "6.24.3"));
  }
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "the 3-bit source is no whole number of its 8-bit elements",
                    11, "6.24.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

}  // namespace
