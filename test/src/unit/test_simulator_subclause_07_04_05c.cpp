#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(MissingRow, ReadsTheDefaultOfItsElementType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C; int x; endclass\n"
                 "  logic [7:0] q [$][$], d [][], t3 [$][$][$];\n"
                 "  int i [$][$];\n"
                 "  string s [$][$];\n"
                 "  real r [$][$];\n"
                 "  C h [$][$];\n"
                 "  integer x;\n"
                 "  initial begin\n"
                 "    q = '{'{8'h01}};\n"
                 "    d = new[1];\n"
                 "    $display(\"%b %b %b\", q[5][0], d[5][0], t3[5][0][0]);\n"
                 "    $display(\"%b %b\", q[x][0], d[x][0]);\n"
                 "    $display(\"%0d [%s] %.1f %0d\", i[5][0], s[5][0], "
                 "r[5][0], h[5][0] == null);\n"
                 "    $display(\"%b %b\", q[5][0][3], i[5][0][3]);\n"
                 "    $display(\"%0d %0d %h\", q.size(), d.size(), q[0][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "xxxxxxxx xxxxxxxx xxxxxxxx\nxxxxxxxx xxxxxxxx\n0 [] 0.0 1\nx 0\n1 1 "
      "01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MissingRow, OfAFixedSizeArrayOnEitherSideReadsDefaults) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [3:0] qf [$][2];\n"
                 "  logic [3:0] fq [2][$];\n"
                 "  int ff [2][2][$];\n"
                 "  int n = 7;\n"
                 "  integer x;\n"
                 "  initial begin\n"
                 "    fq[0] = '{4'h1}; fq[1] = '{4'h2};\n"
                 "    ff[1][1] = '{5};\n"
                 "    $display(\"%b %b\", qf[5][0], qf[x][1]);\n"
                 "    $display(\"%b %b\", fq[n][0], fq[x][0]);\n"
                 "    $display(\"%0d %0d\", fq[n].size(), fq[x].size());\n"
                 "    $display(\"%0d %0d %0d\", ff[n][1].size(), "
                 "ff[1][x].size(), ff[1][1].size());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "xxxx xxxx\nxxxx xxxx\n0 0\n0 0 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MissingRow, TakenWholeIsAnArrayOfItsDeclaredSize) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int q [$][$] = '{'{1, 2}};\n"
                 "  int qf [$][2] = '{'{1, 2}};\n"
                 "  int w [$], v [$], s [$];\n"
                 "  int a [2] = '{3, 4};\n"
                 "  initial begin\n"
                 "    $display(\"%0d %0d %p %p\", q[5].size(), q[5].sum(), "
                 "q[5], qf[5]);\n"
                 "    w = {9, q[5], 8};\n"
                 "    v = '{1}; v = q[5];\n"
                 "    s = '{1}; s = q[5][0:1];\n"
                 "    a = qf[5];\n"
                 "    $display(\"%p %0d %0d %p\", w, v.size(), s.size(), a);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 0 '{} '{0, 0}\n'{9, 8} 0 0 '{0, 0}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MissingRow, AtAnUnknownKeyWarnsAndIsNeverAllocated) {
  const std::string kSrc =
      "module t;\n"
      "  typedef int ints_t [$];\n"
      "  int aq [int][$];\n"
      "  int aa [int][string];\n"
      "  int ad [int][$] = '{default: ints_t'{7, 8}};\n"
      "  integer x;\n"
      "  int v, w, d;\n"
      "  initial begin\n"
      "    v = aq[x][0];\n"
      "    w = aa[x][\"k\"];\n"
      "    d = ad[x][1];\n"
      "    aq[x][0] = 3;\n"
      "    aa[x][\"k\"] = 3;\n"
      "    $display(\"%0d %0d %0d\", v, w, d);\n"
      "    $display(\"%0d %0d %0d\", aq.num(), aa.num(), ad.num());\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCapture(kSrc, f), "0 0 8\n0 0 0\n");
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedWarning(
      diags, "associative array 'aq': index contains x/z", 9, "7.8.6"));
  EXPECT_TRUE(ReportedWarning(diags, "associative array index contains x/z", 12,
                              "7.8.6"));
  EXPECT_TRUE(ReportedWarning(diags, "associative array index contains x/z", 13,
                              "7.8.6"));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MissingRow, AWriteThroughAnInvalidIndexIsIgnoredWithAWarning) {
  const std::string kSrc =
      "module t;\n"
      "  int q [$][$] = '{'{1}};\n"
      "  int d [][];\n"
      "  int fq [2][$];\n"
      "  int n = 3;\n"
      "  integer x;\n"
      "  initial begin\n"
      "    d = new[1]; d[0] = '{1}; fq[0] = '{1};\n"
      "    q[3][0] = 9;\n"
      "    q[x][0] = 9;\n"
      "    q[1][1] = 9;\n"
      "    q[3][0][2] = 1'b1;\n"
      "    q[3] = '{5};\n"
      "    d[1][0] = 9;\n"
      "    d[x][0] = 9;\n"
      "    d[1] = '{5};\n"
      "    fq[n][0] = 9;\n"
      "    fq[x][0] = 9;\n"
      "    $display(\"%p %p %p\", q, d, fq);\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCapture(kSrc, f), "'{'{1}} '{'{1}} '{'{1}, '{}}\n");
  const auto& diags = f.diag.Diagnostics();
  for (const uint32_t kLine : {9U, 11U, 12U, 13U}) {
    EXPECT_TRUE(ReportedWarning(diags, "queue write index out of bounds", kLine,
                                "7.10.1"))
        << kLine;
  }
  EXPECT_TRUE(
      ReportedWarning(diags, "queue write index contains x/z", 10, "7.10.1"));
  for (const uint32_t kLine : {14U, 16U, 17U}) {
    EXPECT_TRUE(ReportedWarning(diags, "array write index out of bounds", kLine,
                                "7.4.5"))
        << kLine;
  }
  for (const uint32_t kLine : {15U, 18U}) {
    EXPECT_TRUE(ReportedWarning(diags, "array write index contains x/z", kLine,
                                "7.4.5"))
        << kLine;
  }
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MissingRow, AWriteOnePastTheLastOfAQueueAppendsTheRow) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int q [$][$] = '{'{1}};\n"
          "  int q3 [$][$][$];\n"
          "  int qf [$][2];\n"
          "  int qd [$][];\n"
          "  int ao [int][$];\n"
          "  logic [7:0] v [$][$];\n"
          "  task automatic give(output int a [$]);\n"
          "    a = '{6, 7};\n"
          "  endtask\n"
          "  initial begin\n"
          "    q[1][0] = 4;\n"
          "    q[1][1] = 5;\n"
          "    q[$+1] = '{5, 6};\n"
          "    q[3] = {>>{32'd1, 32'd2}};\n"
          "    give(q[4]);\n"
          "    give(ao[5]);\n"
          "    q3[0][0][0] = 7;\n"
          "    qf[0][1] = 8;\n"
          "    qd[0] = new[3];\n"
          "    v[0][0][3] = 1'b1;\n"
          "    $display(\"%p\", q);\n"
          "    $display(\"%p %p\", q3, qf);\n"
          "    $display(\"%0d %0d %b\", qd.size(), qd[0].size(), v[0][0]);\n"
          "    $display(\"%0d %p\", ao.num(), ao[5]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "'{'{1}, '{4, 5}, '{5, 6}, '{1, 2}, '{6, 7}}\n'{'{'{7}}} '{'{0, 8}}\n1 3 "
      "xxxx1xxx\n1 '{6, 7}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MissingRow, AFullBoundedQueueTakesNoFurtherRow) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int b [$:1][$] = '{'{1}, '{2}};\n"
                       "  initial begin\n"
                       "    b[2][0] = 9;\n"
                       "    $display(\"%p\", b);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{'{1}, '{2}}\n");
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "bounded queue overflow in indexed write", 4,
                              "7.10.5"));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MissingRow, OfAClassPropertyFollowsTheSameRules) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C;\n"
          "    int q [$][$] = '{'{1}};\n"
          "    int fq [2][$];\n"
          "    int fq2 [2][2][$];\n"
          "    logic [3:0] m [2][2];\n"
          "    logic [3:0] w [1:2][2][2];\n"
          "    function void put(int i, integer x);\n"
          "      q[2][0] = 5;\n"
          "      fq[i][0] = 9; fq[x][0] = 9;\n"
          "      fq2[i][0][0] = 9;\n"
          "      m[i][0] = 9; m[x][0] = 9;\n"
          "    endfunction\n"
          "  endclass\n"
          "  C c = new;\n"
          "  int n = 7;\n"
          "  integer x;\n"
          "  initial begin\n"
          "    c.q[1][0] = 4;\n"
          "    c.put(n, x);\n"
          "    {>>{c.q[3]}} = 64'h00000006_00000007;\n"
          "    c.q[9][0] = 9;\n"
          "    c.fq[n][0] = 9;\n"
          "    c.fq2[x][0][0] = 9;\n"
          "    c.m[n][1] = 9; c.m[1][1] = 4'h6;\n"
          "    c.w[0][1][1] = 9; c.w[n][1][1] = 9; c.w[2][1][1] = 4'h5;\n"
          "    $display(\"%p %p\", c.q, c.fq);\n"
          "    $display(\"%0d %0d\", c.fq[n].size(), c.fq2[n][0].size());\n"
          "    $display(\"%b %b %b %b\", c.m[n][0], c.m[x][0], c.m[n][1], "
          "c.m[1][1]);\n"
          "    $display(\"%b %b %b\", c.w[0][1][1], c.w[n][1][1], "
          "c.w[2][1][1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "'{'{1}, '{4}, '{5}, '{6, 7}} '{'{}, '{}}\n0 0\nxxxx xxxx xxxx "
      "0110\nxxxx xxxx 0101\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MissingRow, OfADynamicArrayTakesNoRowGivenWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int d [][2];\n"
          "  int e [2][2] = '{'{3, 4}, '{5, 6}};\n"
          "  initial begin\n"
          "    d = new[2];\n"
          "    d[1] = e[0];\n"
          "    d[5] = e[0];\n"
          "    d[2] = e[1];\n"
          "    $display(\"%0d %0d %0d %p\", d.size(), d[5][0], d[2][1], d);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 0 0 '{'{0, 0}, '{3, 4}}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MissingRow, AllocatedByPassingItByReferenceHoldsNoElement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int aq [string][$], ad [int][];\n"
          "  task automatic look(ref int q [$]); endtask\n"
          "  task automatic peek(ref int d []); endtask\n"
          "  initial begin\n"
          "    look(aq[\"n\"]); peek(ad[3]);\n"
          "    $display(\"%0d %0d %0d %0d\", aq.num(), aq[\"n\"].size(),\n"
          "             ad.num(), ad[3].size());\n"
          "    aq[\"n\"].push_back(4); ad[3] = new[2]; ad[3][1] = 5;\n"
          "    $display(\"%0d %0d %0d %0d\", aq[\"n\"].size(), aq[\"n\"][0],\n"
          "             ad[3].size(), ad[3][1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 0 1 0\n1 4 2 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
