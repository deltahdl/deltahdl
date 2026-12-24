#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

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

constexpr const char* kElementsOfHandles =
    "module t;\n"
    "  class C;\n"
    "    int past [$] = '{4, 6};\n"
    "    int m [string];\n"
    "    C peer;\n"
    "    C kids [$];\n"
    "    C row [2];\n"
    "    C dyn [];\n"
    "  endclass\n"
    "  C ha [2];\n"
    "  C hd [];\n"
    "  C hq [$];\n"
    "  C hs [string];\n"
    "  C a, b, c, d;\n"
    "  int q [$];\n"
    "  int x, y, z, runs, made;\n"
    "  function int idx(); runs++; return 0; endfunction\n"
    "  function C mk(); made++; return a; endfunction\n"
    "  initial begin\n"
    "    a = new; b = new; c = new; d = new;\n"
    "    hd = new[2];\n"
    "    ha[1] = a; hd[1] = b; hq.push_back(c); hs[\"k\"] = d;\n";

void ExpectPrintedByElements(const std::string& body,
                             const std::string& expected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(kElementsOfHandles + body + "  end\nendmodule\n", f),
            expected);
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, AQueueMethodRunsOnThePropertyOfAnElementsObject) {
  ExpectPrintedByElements(
      "    ha[1].past.push_back(7); hd[1].past.push_front(3);\n"
      "    hq[0].past.insert(1, 5); hs[\"k\"].past.delete(0);\n"
      "    $display(\"%p %p %p %p\", a.past, b.past, c.past, d.past);\n"
      "    $display(\"%0d %0d %0d %0d\", ha[1].past.size(), "
      "hd[1].past.size(), hq[0].past.size(), hs[\"k\"].past.size());\n"
      "    x = ha[1].past.pop_front(); y = hd[1].past.pop_back();\n"
      "    ha[1].past.reverse(); hq[0].past.rsort();\n"
      "    $display(\"%0d %0d %p %p %p\", x, y, a.past, b.past, c.past);\n"
      "    $display(\"%0d %0d\", ha[1].past.sum(), hs[\"k\"].past.sum());\n",
      "'{4, 6, 7} '{3, 4, 6} '{4, 5, 6} '{6}\n"
      "3 3 3 1\n"
      "4 6 '{7, 6} '{3, 4} '{6, 5, 4}\n"
      "13 6\n");
}

TEST(ObjectPropertySim, AQueueOfAnElementsObjectIsReadAndWritten) {
  ExpectPrintedByElements(
      "    ha[1].past[0] = 9; hd[1].past[1] = 8; hq[0].past[2] = 1;\n"
      "    hs[\"k\"].past[0] = ha[1].past[1];\n"
      "    $display(\"%p %p %p %p\", a.past, b.past, c.past, d.past);\n"
      "    $display(\"%0d %0d %p\", ha[1].past[0], hq[0].past[$], "
      "ha[1].past);\n"
      "    q = ha[1].past;\n"
      "    hd[1].past = hq[0].past;\n"
      "    hs[\"k\"].past = '{1, 2, 3};\n"
      "    hq[0].past = {q, hs[\"k\"].past[2]};\n"
      "    $display(\"%p %p %p %p\", q, b.past, c.past, d.past);\n",
      "'{9, 6} '{4, 8} '{4, 6, 1} '{6, 6}\n"
      "9 1 '{9, 6}\n"
      "'{9, 6} '{4, 6, 1} '{9, 6, 3} '{1, 2, 3}\n");
}

TEST(ObjectPropertySim, AnAssociativeArrayOfAnElementsObjectIsReached) {
  ExpectPrintedByElements(
      "    ha[1].m[\"a\"] = 3; hq[0].m[\"b\"] = 4; hs[\"k\"].m[\"c\"] = 5;\n"
      "    $display(\"%0d %0d %0d\", ha[1].m.num(), ha[1].m[\"a\"], "
      "ha[1].m.exists(\"b\"));\n"
      "    hq[0].m.delete(\"b\");\n"
      "    $display(\"%0d %0d\", c.m.num(), d.m[\"c\"]);\n"
      "    hs[\"k\"].m = ha[1].m;\n"
      "    $display(\"%0d %0d %0d\", d.m.num(), d.m[\"a\"], "
      "d.m.exists(\"c\"));\n",
      "1 3 0\n0 5\n1 3 0\n");
}

TEST(ObjectPropertySim, AnElementOfAPropertyOrACallGivesItsObjectsQueue) {
  ExpectPrintedByElements(
      "    a.peer = b; a.kids.push_back(b); a.row[1] = c;\n"
      "    b.past = '{1, 2, 3, 4};\n"
      "    ha[1].peer.past.push_back(7);\n"
      "    x = a.kids[idx()].past.pop_front();\n"
      "    y = mk().kids[0].past.pop_back();\n"
      "    z = mk().row[1].past.size();\n"
      "    $display(\"%0d %0d %0d %0d %0d %p\", x, y, z, runs, made, "
      "b.past);\n",
      "1 7 2 1 2 '{2, 3, 4}\n");
}

TEST(ObjectPropertySim, AnElementOfTheQueueOfACallsObjectIsAnItem) {
  ExpectPrintedByElements(
      "    a.kids.push_back(b); b.past = '{1, 2, 3};\n"
      "    q = {mk().kids[0].past[1], 9};\n"
      "    $display(\"%p\", q);\n",
      "'{2, 9}\n");
}

TEST(ObjectPropertySim, AStructuresMemberIsNotTakenForAnObjectsProperty) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct packed {\n"
                       "    logic [31:0] past;\n"
                       "  } s_t;\n"
                       "  typedef struct packed {\n"
                       "    s_t in;\n"
                       "  } n_t;\n"
                       "  class C;\n"
                       "    int past [$] = '{4, 6};\n"
                       "  endclass\n"
                       "  s_t s, sa [2];\n"
                       "  n_t n;\n"
                       "  C a, b;\n"
                       "  int q [$];\n"
                       "  initial begin\n"
                       "    a = new; b = new;\n"
                       "    sa[0] = 1; sa[1] = 2;\n"
                       "    q = {sa[0].past, sa[1].past, 3};\n"
                       "    $display(\"%p\", q);\n"
                       "    s = 1; n = 2;\n"
                       "    q = {s.past, n.in.past, 3};\n"
                       "    $display(\"%p\", q);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{1, 2, 3}\n'{1, 2, 3}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, ASemaphoreAndAMailboxOfAnElementsObjectAreReached) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    semaphore s;\n"
                       "    mailbox mb;\n"
                       "    function new(); s = new(1); mb = new; endfunction\n"
                       "  endclass\n"
                       "  C ha [2];\n"
                       "  C hq [$];\n"
                       "  int x;\n"
                       "  initial begin\n"
                       "    ha[0] = new;\n"
                       "    hq.push_back(ha[0]);\n"
                       "    ha[0].mb.put(5);\n"
                       "    $display(\"%0d %0d %0d\", ha[0].mb.num(), "
                       "ha[0].s.try_get(1), hq[0].s.try_get(1));\n"
                       "    hq[0].mb.get(x);\n"
                       "    ha[0].s = new(3);\n"
                       "    $display(\"%0d %0d %0d\", x, ha[0].mb.num(), "
                       "hq[0].s.try_get(3));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1 0\n5 0 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, ANullSemaphoreOfAnElementsObjectIsNamedInTheReport) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  class D;\n"
      "    semaphore s;\n"
      "  endclass\n"
      "  D hd [1];\n"
      "  initial begin\n"
      "    hd[0] = new;\n"
      "    hd[0].s.put(1);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "method 'put' called through the null handle 'hd[0].s'", 8, "8.4"));
}

TEST(ObjectPropertySim, ForeachRunsOverTheQueueOfAnElementsObject) {
  ExpectPrintedByElements(
      "    a.dyn = new[2]; a.dyn[1] = b;\n"
      "    ha[1].dyn[1].past.push_back(5);\n"
      "    foreach (ha[1].past[i]) x += ha[1].past[i] * (i + 1);\n"
      "    foreach (a.dyn[1].past[i]) y += a.dyn[1].past[i] * (i + 1);\n"
      "    $display(\"%0d %0d %p\", x, y, b.past);\n",
      "16 31 '{4, 6, 5}\n");
}

TEST(ObjectPropertySim, AnEventOfAnElementsObjectIsWaitedForAndTriggered) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    event ev;\n"
                       "  endclass\n"
                       "  typedef struct { C h; byte n; } s_t;\n"
                       "  C ha [2];\n"
                       "  s_t sa [2];\n"
                       "  int t1, t2;\n"
                       "  initial begin\n"
                       "    ha[1] = new; sa[1].h = new;\n"
                       "    fork\n"
                       "      begin @(ha[1].ev); t1 = $time; end\n"
                       "      begin @(sa[1].h.ev); t2 = $time; end\n"
                       "      begin #2 -> ha[1].ev; #1 -> sa[1].h.ev; end\n"
                       "    join\n"
                       "    $display(\"%0d %0d\", t1, t2);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, AQueueOfTheObjectAStructureHoldsIsReached) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    int past [$] = '{4, 6};\n"
                 "    int m [string];\n"
                 "  endclass\n"
                 "  typedef struct { C h; byte n; } cell_t;\n"
                 "  typedef struct { C hs [2]; cell_t c; cell_t cs [2]; } "
                 "box_t;\n"
                 "  class H;\n"
                 "    cell_t st;\n"
                 "  endclass\n"
                 "  cell_t sa [2];\n"
                 "  box_t x;\n"
                 "  H ha [2];\n"
                 "  H o;\n"
                 "  C a, b, c, d, e;\n"
                 "  int q [$];\n"
                 "  initial begin\n"
                 "    a = new; b = new; c = new; d = new; e = new;\n"
                 "    o = new; ha[1] = o;\n"
                 "    sa[1].h = a; x.hs[0] = b; x.c.h = c; x.cs[1].h = d;\n"
                 "    o.st.h = e;\n"
                 "    sa[1].h.past.push_back(7); sa[1].h.past[0] = 1;\n"
                 "    x.hs[0].past.push_front(3); x.c.h.past.insert(1, 5);\n"
                 "    x.cs[1].h.past.delete(0);\n"
                 "    ha[1].st.h.past.push_back(9);\n"
                 "    $display(\"%p %p %p %p %p\", a.past, b.past, c.past, "
                 "d.past, e.past);\n"
                 "    $display(\"%0d %0d %0d %0d %0d\", sa[1].h.past.size(), "
                 "x.hs[0].past[0], x.c.h.past[1], x.cs[1].h.past.size(), "
                 "ha[1].st.h.past[2]);\n"
                 "    q = {sa[1].h.past, 2};\n"
                 "    sa[1].h.m[\"k\"] = 3;\n"
                 "    $display(\"%p %0d %0d\", q, sa[1].h.m.num(), "
                 "a.m[\"k\"]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "'{1, 6, 7} '{3, 4, 6} '{4, 5, 6} '{6} '{4, 6, 9}\n"
      "3 3 5 1 9\n"
      "'{1, 6, 7, 2} 1 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, AHandleInAStructureReachesItsDeclaredClassesMembers) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  class B;\n"
                "    int past [$] = '{1};\n"
                "    int v = 5;\n"
                "    function int who(); return 1; endfunction\n"
                "  endclass\n"
                "  class D extends B;\n"
                "    int past [$] = '{2, 2};\n"
                "    int v = 6;\n"
                "    function int who(); return 2; endfunction\n"
                "  endclass\n"
                "  typedef struct { B h; byte n; } cell_t;\n"
                "  typedef struct { cell_t c; } box_t;\n"
                "  class H;\n"
                "    cell_t st;\n"
                "  endclass\n"
                "  cell_t s, sa [2];\n"
                "  box_t x;\n"
                "  H ha [2];\n"
                "  H o;\n"
                "  D d;\n"
                "  function cell_t mks(); return s; endfunction\n"
                "  initial begin\n"
                "    d = new; o = new; ha[1] = o;\n"
                "    s.h = d; sa[1].h = d; x.c.h = d; o.st.h = d;\n"
                "    $display(\"%0d %0d %0d %0d %0d\", s.h.past.size(), "
                "sa[1].h.past.size(), x.c.h.past.size(), "
                "ha[1].st.h.past.size(), mks().h.past.size());\n"
                "    $display(\"%0d %0d %0d %0d %0d\", s.h.who(), "
                "sa[1].h.who(), x.c.h.who(), ha[1].st.h.who(), "
                "mks().h.who());\n"
                "    s.h.v <= 8;\n"
                "    #1 $display(\"%0d %0d %0d\", d.v, s.h.v, d.past.size());\n"
                "  end\n"
                "endmodule\n",
                f),
            "1 1 1 1 1\n"
            "1 1 1 1 1\n"
            "6 8 2\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, AQueueIsReachedThroughAnotherInstancesHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "class C;\n"
                "  int past [$] = '{4, 6};\n"
                "endclass\n"
                "class D extends C;\n"
                "  int past [$] = '{2};\n"
                "endclass\n"
                "module sub;\n"
                "  typedef struct { C h; byte n; } s_t;\n"
                "  C ha [2];\n"
                "  C hq [$];\n"
                "  C o;\n"
                "  s_t s, sa [2];\n"
                "  D d;\n"
                "  initial begin\n"
                "    d = new; o = d; ha[1] = d; hq.push_back(d);\n"
                "    s.h = d; sa[1].h = d;\n"
                "  end\n"
                "endmodule\n"
                "module t;\n"
                "  sub u1 ();\n"
                "  initial #1 begin\n"
                "    u1.ha[1].past.push_back(7); u1.hq[0].past.push_back(8);\n"
                "    u1.s.h.past.push_back(9); u1.sa[1].h.past.push_back(1);\n"
                "    $display(\"%p %0d %0d\", u1.o.past, u1.ha[1].past.size(), "
                "u1.d.past.size());\n"
                "  end\n"
                "endmodule\n",
                f),
            "'{4, 6, 7, 8, 9, 1} 6 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, AQueueOfAHandleTwoStructuresDeepInAnObjectIsReached) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int past [$] = '{4, 6};\n"
                       "  endclass\n"
                       "  typedef struct { C h; byte n; } cell_t;\n"
                       "  typedef struct { byte k; cell_t c; } box_t;\n"
                       "  class H;\n"
                       "    box_t st;\n"
                       "  endclass\n"
                       "  H ha [2];\n"
                       "  H o;\n"
                       "  C a;\n"
                       "  int q [$];\n"
                       "  initial begin\n"
                       "    a = new; o = new; ha[1] = o;\n"
                       "    o.st.c.h = a;\n"
                       "    ha[1].st.c.h.past.push_back(7);\n"
                       "    q = {ha[1].st.c.h.past, 2};\n"
                       "    $display(\"%p %0d %0d %p\", a.past, "
                       "ha[1].st.c.h.past.size(), ha[1].st.c.h.past[2], q);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{4, 6, 7} 3 7 '{4, 6, 7, 2}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim, AnElementsHandleWritesItsObjectsProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C; int v; endclass\n"
          "  C ha [2], hd [], hq [$], hs [string], hi [int];\n"
          "  C a, b, c, d, e;\n"
          "  int k = 1;\n"
          "  initial begin\n"
          "    a = new; b = new; c = new; d = new; e = new;\n"
          "    hd = new[2];\n"
          "    ha[1] = a; hd[1] = b; hq.push_back(e); hq.push_back(c);\n"
          "    hs[\"k\"] = d; hi[7] = e;\n"
          "    ha[k].v = 1; hd[k].v = 2; hq[k].v = 3; hs[\"k\"].v = 4;\n"
          "    hi[k + 6].v = 5;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", a.v, b.v, c.v, d.v, e.v);\n"
          "    hq[$].v = 6; hq[0].v = 7;\n"
          "    $display(\"%0d %0d %0d\", c.v, e.v, hi[7].v);\n"
          "    hq[k].v += 10; hs[\"k\"].v++; hd[k].v--; hq[$ - 1].v -= 3;\n"
          "    $display(\"%0d %0d %0d %0d\", c.v, d.v, b.v, e.v);\n"
          "    foreach (hq[i]) hq[i].v = 20 + i;\n"
          "    $display(\"%0d %0d\", e.v, c.v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 2 3 4 5\n6 7 7\n16 5 1 4\n20 21\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim, AChainOnAnElementWritesTheObjectItEndsAt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef struct { byte lo; int hi; } pair_t;\n"
          "  class C;\n"
          "    int v;\n"
          "    logic [7:0] b = 8'h00;\n"
          "    string s = \"cat\";\n"
          "    pair_t p;\n"
          "    int row [3];\n"
          "    C n;\n"
          "    C ma [2];\n"
          "    C mq [$];\n"
          "  endclass\n"
          "  C hq [$];\n"
          "  C hs [string];\n"
          "  C a, c, d;\n"
          "  int k = 1;\n"
          "  initial begin\n"
          "    a = new; c = new; d = new;\n"
          "    hq.push_back(d); hq.push_back(a); hs[\"k\"] = a;\n"
          "    hq[k].n = new; hq[k].n.v = 8;\n"
          "    hq[k].ma[1] = c; hq[k].ma[k].v = 9;\n"
          "    hs[\"k\"].mq.push_back(d); hs[\"k\"].mq[0].v = 10;\n"
          "    $display(\"%0d %0d %0d\", a.n.v, c.v, d.v);\n"
          "    hq[k].b[3:0] = 4'h9; hq[k].b[7] = 1'b1;\n"
          "    hq[k].s[0] = \"b\"; hq[k].p.hi = 11; hs[\"k\"].p.lo = 12;\n"
          "    hs[\"k\"].row[2] = 13;\n"
          "    {hq[0].v, hq[k].v} = {32'd14, 32'd15};\n"
          "    $display(\"%h %s %0d %0d %0d %0d %0d\", a.b, a.s, a.p.hi,\n"
          "             a.p.lo, a.row[2], d.v, a.v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "8 9 10\n89 bat 11 12 13 14 15\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim, AnElementOfAPropertyWritesItsObjectInAndOutOfTheClass) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C; int v, w, u; endclass\n"
          "class B;\n"
          "  C q [$];\n"
          "  C aa [int];\n"
          "  static C sq [$];\n"
          "  function void put(C x, int n);\n"
          "    q.push_back(x); q[0].v = n; this.q[0].w = n + 1;\n"
          "    aa[3] = x; aa[3].u = n + 2;\n"
          "  endfunction\n"
          "  static function void keep(C x, int n);\n"
          "    sq.push_back(x); sq[0].v = n; B::sq[0].w = n + 1;\n"
          "  endfunction\n"
          "endclass\n"
          "module t;\n"
          "  B b = new;\n"
          "  C x = new, y = new, z = new;\n"
          "  initial begin\n"
          "    C lq [$];\n"
          "    b.put(x, 5); B::keep(y, 8);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", x.v, x.w, x.u, y.v, y.w);\n"
          "    b.q[0].v = 10; b.aa[3].w = 11; B::sq[0].u = 12;\n"
          "    lq.push_back(z); lq[0].v = 13; lq[$].w = 14;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", x.v, x.w, y.u, z.v, z.w);\n"
          "  end\n"
          "endmodule\n",
          f),
      "5 6 7 8 9\n10 11 12 13 14\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim, AnElementsHandleWritesThePropertyItsOwnClassDeclares) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class P; int v; endclass\n"
                       "class D extends P; int v; endclass\n"
                       "class X #(type T = logic [3:0]); T v; endclass\n"
                       "module t;\n"
                       "  P pq [$];\n"
                       "  P ps [string];\n"
                       "  P p;\n"
                       "  D d = new;\n"
                       "  X #(logic [6:0]) xq [$];\n"
                       "  X #(logic [6:0]) x = new;\n"
                       "  initial begin\n"
                       "    p = d; d.v = 1;\n"
                       "    pq.push_back(d); pq[0].v = 5;\n"
                       "    $display(\"%0d %0d %0d\", p.v, d.v, pq[0].v);\n"
                       "    ps[\"k\"] = d; ps[\"k\"].v = 6;\n"
                       "    $display(\"%0d %0d\", p.v, d.v);\n"
                       "    xq.push_back(x); xq[0].v = 300;\n"
                       "    $display(\"%0d\", x.v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 1 5\n6 1\n44\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim, AWriteThroughAnElementEndsAWaitOnAnExpressionOfIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; int v; C ma [2]; endclass\n"
                       "  C o, c, d;\n"
                       "  C hq [$];\n"
                       "  int hits;\n"
                       "  initial begin\n"
                       "    o = new; c = new; d = new;\n"
                       "    o.ma[0] = c; hq.push_back(d);\n"
                       "    #2 o.ma[0].v = 5;\n"
                       "    #1 $display(\"%0d\", hits);\n"
                       "    hq[0].v = 6;\n"
                       "    #1 $display(\"%0d\", hits);\n"
                       "  end\n"
                       "  initial begin #1 @(o.ma[0].v + 1); hits += 1; end\n"
                       "  initial begin #1 @(hq[0].v + 1); hits += 10; end\n"
                       "endmodule\n",
                       f),
            "1\n11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim, ANonblockingWriteThroughAnElementKeepsItsObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; int v; C n; endclass\n"
                       "  C q [$], aa [string];\n"
                       "  C a, b, c;\n"
                       "  initial begin\n"
                       "    a = new; b = new; c = new; a.n = c;\n"
                       "    q.push_back(a); aa[\"k\"] = b;\n"
                       "    q[0].v <= 9; aa[\"k\"].v <= 8; q[0].n.v <= 7;\n"
                       "    q[0] = b; aa[\"k\"] = c;\n"
                       "    $display(\"%0d %0d %0d\", a.v, b.v, c.v);\n"
                       "    #1 $display(\"%0d %0d %0d\", a.v, b.v, c.v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0 0\n9 8 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim, AnElementsHandleIsFollowedInEveryScopeThatDeclaresIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C; int v; endclass\n"
                 "C uq [$], ua [int];\n"
                 "function void keep(C x);\n"
                 "  uq.push_back(x); uq[0].v = 3;\n"
                 "  ua[7] = x; ua[7].v += 20;\n"
                 "endfunction\n"
                 "interface ifc;\n"
                 "  C q [$], aa [int];\n"
                 "  function void put(C x);\n"
                 "    q.push_back(x); q[0].v = 4;\n"
                 "    aa[2] = x; aa[2].v += 10;\n"
                 "  endfunction\n"
                 "endinterface\n"
                 "program prg;\n"
                 "  C q [$], aa [int];\n"
                 "  C z = new;\n"
                 "  initial begin\n"
                 "    #2 q.push_back(z); q[0].v = 8; $display(\"%0d\", z.v);\n"
                 "    aa[4] = z; aa[4].v += 3; $display(\"%0d\", z.v);\n"
                 "  end\n"
                 "endprogram\n"
                 "module t;\n"
                 "  ifc i();\n"
                 "  prg r();\n"
                 "  C x = new;\n"
                 "  initial begin\n"
                 "    keep(x); $display(\"%0d\", x.v);\n"
                 "    uq[0].v = 5; $display(\"%0d\", x.v);\n"
                 "    i.put(x); $display(\"%0d\", x.v);\n"
                 "    i.q[0].v = 6; i.aa[2].v++; $display(\"%0d\", x.v);\n"
                 "    ua[7].v = 9; $display(\"%0d\", x.v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "23\n5\n14\n7\n9\n8\n11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim, APathPastAnElementReadsThroughEveryHandleOnIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef struct { byte hi; byte lo; } pair_t;\n"
          "  class P; int v = 3; endclass\n"
          "  class D extends P; int v = 4; endclass\n"
          "  class C;\n"
          "    int v;\n"
          "    string s = \"cat\";\n"
          "    pair_t st;\n"
          "    P p;\n"
          "    C n;\n"
          "    C kids [$];\n"
          "  endclass\n"
          "  C q [$], d [], aa [string], fa [2], a, b, c;\n"
          "  D x = new;\n"
          "  int i = 1;\n"
          "  initial begin\n"
          "    a = new; b = new; c = new;\n"
          "    a.n = b; b.n = c; a.kids.push_back(c); a.kids.push_back(a);\n"
          "    b.v = 7; c.v = 8; c.s = \"dog\"; b.st.hi = 5; b.p = x;\n"
          "    q.push_back(c); q.push_back(a);\n"
          "    d = new[2]; d[1] = a; aa[\"k\"] = a; fa[1] = a;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", q[1].n.v, d[i].n.v,\n"
          "             aa[\"k\"].n.v, fa[1].n.v, fa[i].n.v);\n"
          "    $display(\"%0d %s %0d %0d\", q[1].n.n.v, q[i].n.n.s,\n"
          "             d[1].n.st.hi, fa[1].n.p.v);\n"
          "    $display(\"%0d %0d\", a.kids[1].n.v, q[$].kids[i].n.n.v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "7 7 7 7 7\n8 dog 5 3\n7 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim, APathPastAnElementOfAPropertyIsReadInAndOutOfTheClass) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  int v;\n"
                 "  C n;\n"
                 "  C kids [$];\n"
                 "  static C all [$];\n"
                 "  function int own();\n"
                 "    return kids[0].n.v * 100 + this.kids[1].n.v * 10 +\n"
                 "           all[0].n.v;\n"
                 "  endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  C a = new, b = new, c = new;\n"
                 "  initial begin\n"
                 "    a.v = 1; b.v = 2; c.v = 3;\n"
                 "    a.n = b; b.n = c; c.n = a;\n"
                 "    a.kids.push_back(a); a.kids.push_back(b);\n"
                 "    C::all.push_back(c);\n"
                 "    $display(\"%0d %0d\", a.own(), C::all[0].n.n.v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "231 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
