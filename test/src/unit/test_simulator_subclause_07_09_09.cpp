#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(AssocArrayAssignment, CopiesEntriesIntKeyed) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[int];\n"
      "  int dst[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    src[1] = 10;\n"
      "    src[2] = 20;\n"
      "    dst = src;\n"
      "    result = dst[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(AssocArrayAssignment, CopiesEntriesStringKeyed) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[string];\n"
      "  int dst[string];\n"
      "  int result;\n"
      "  initial begin\n"
      "    src[\"hello\"] = 42;\n"
      "    dst = src;\n"
      "    result = dst[\"hello\"];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 42u);
}

TEST(AssocArrayAssignment, ClearsTargetEntries) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[int];\n"
      "  int dst[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    dst[99] = 999;\n"
      "    dst[100] = 1000;\n"
      "    src[1] = 10;\n"
      "    dst = src;\n"
      "    result = dst.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1u);
}

TEST(AssocArrayAssignment, SourceUnchangedAfterCopy) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[int];\n"
      "  int dst[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    src[1] = 42;\n"
      "    dst = src;\n"
      "    dst[1] = 100;\n"
      "    result = src[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 42u);
}

TEST(AssocArrayAssignment, EmptySourceClearsTarget) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[int];\n"
      "  int dst[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    dst[1] = 10;\n"
      "    dst[2] = 20;\n"
      "    dst = src;\n"
      "    result = dst.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(AssocArrayAssignment, AllEntriesCopied) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[int];\n"
      "  int dst[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    src[1] = 10;\n"
      "    src[2] = 20;\n"
      "    src[3] = 30;\n"
      "    dst = src;\n"
      "    result = dst[1] + dst[2] + dst[3];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 60u);
}

TEST(AssocArrayAssignment, PropertyOnEitherSideIsCopiedWhole) {
  auto v = RunAndGet(
      "class P;\n"
      "  int m[int];\n"
      "endclass\n"
      "module t;\n"
      "  int x[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    static P a = new, b = new;\n"
      "    x[1] = 5; x[2] = 6;\n"
      "    a.m = x;\n"
      "    a.m[3] = 7;\n"
      "    b.m = a.m;\n"
      "    x = a.m;\n"
      "    result = a.m.num() * 100 + b.m.num() * 10 + x.num();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 333u);
}

TEST(AssocArrayAssignment, ClassKeyedPropertyCopiedInAMethodOutlivesTheSource) {
  auto v = RunAndGet(
      "class P;\n"
      "  typedef bit edges_t[P];\n"
      "  edges_t succ;\n"
      "  function void take(P o);\n"
      "    succ = o.succ;\n"
      "    o.succ.delete();\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    static P a = new, b = new, c = new, d = new;\n"
      "    a.succ[b] = 1;\n"
      "    a.succ[c] = 1;\n"
      "    d.take(a);\n"
      "    result = d.succ.num() * 10 + a.succ.num() + d.succ.exists(b) * "
      "100;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 120u);
}

constexpr std::string_view kReturnedMemberClasses =
    "class C;\n"
    "  int m [int];\n"
    "  int ms [string];\n"
    "  static int sm [int];\n"
    "  function C self(); return this; endfunction\n"
    "endclass\n"
    "typedef C ch_t;\n"
    "typedef struct { int a [int]; int k; } st_t;\n";

TEST(AssocArrayAssignment, AMemberOfAFunctionsResultIsCopiedWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          std::string(kReturnedMemberClasses) +
              "module t;\n"
              "  int calls;\n"
              "  C h;\n"
              "  function C mc();\n"
              "    calls++;\n"
              "    mc = new;\n"
              "    mc.m[1] = 5; mc.m[2] = 6; mc.ms[\"x\"] = 7;\n"
              "  endfunction\n"
              "  function ch_t mt(); mt = new; mt.m[8] = 4; endfunction\n"
              "  function C mnull(); return null; endfunction\n"
              "  function st_t mk_s(); mk_s.a[3] = 8; endfunction\n"
              "  function st_t mk_e(); mk_e.k = 1; endfunction\n"
              "  int aa [int];\n"
              "  int as [string];\n"
              "  initial begin\n"
              "    aa[9] = 1;\n"
              "    aa = mc().m;\n"
              "    $display(\"%0d %0d %0d %0d %0d\", aa.num(), aa[1], aa[2],\n"
              "        aa.exists(9), calls);\n"
              "    as = mc().ms;\n"
              "    h = new;\n"
              "    h.m[4] = 2;\n"
              "    aa = h.self().m;\n"
              "    $display(\"%0d %0d %0d %0d\", as.num(), as[\"x\"], "
              "aa.num(),\n"
              "        aa[4]);\n"
              "    aa = mt().m;\n"
              "    $display(\"%0d %0d\", aa.num(), aa[8]);\n"
              "    aa = mk_s().a;\n"
              "    $display(\"%0d %0d\", aa.num(), aa[3]);\n"
              "    aa = mk_e().a;\n"
              "    $display(\"%0d\", aa.num());\n"
              "    C::sm[5] = 3;\n"
              "    aa = mnull().sm;\n"
              "    $display(\"%0d %0d\", aa.num(), aa[5]);\n"
              "  end\n"
              "endmodule\n",
          f),
      "2 5 6 0 1\n1 7 1 2\n1 4\n1 8\n0\n1 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArrayAssignment, AMemberOfAMethodsResultIsCopiedWholeInAClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kReturnedMemberClasses) +
                           "class K;\n"
                           "  int ka [int];\n"
                           "  function C mk(); mk = new; mk.m[1] = 5; "
                           "endfunction\n"
                           "  function void run();\n"
                           "    ka[7] = 1;\n"
                           "    ka = mk().m;\n"
                           "    $display(\"%0d %0d\", ka.num(), ka[1]);\n"
                           "  endfunction\n"
                           "endclass\n"
                           "module t;\n"
                           "  K k;\n"
                           "  initial begin\n"
                           "    k = new;\n"
                           "    k.run();\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "1 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArrayAssignment, APropertyOfANullReturnedHandleIsReported) {
  SimFixture f;
  auto* design = ElaborateSrc(std::string(kReturnedMemberClasses) +
                                  "module t;\n"
                                  "  function C mnull(); return null; "
                                  "endfunction\n"
                                  "  int aa [int];\n"
                                  "  initial aa = mnull().m;\n"
                                  "endmodule\n",
                              f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "property 'm' read through a null handle", 12,
                            "8.4"));
}

TEST(AssocArrayAssignment, AnAssignmentToTheWholeArrayEndsAWaitOnIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int map_t[int];\n"
                       "  class C;\n"
                       "    int p[int];\n"
                       "    static int s[int];\n"
                       "  endclass\n"
                       "  map_t aa;\n"
                       "  map_t bb = '{1: 5};\n"
                       "  C h = new;\n"
                       "  function automatic map_t two();\n"
                       "    map_t r;\n"
                       "    r[1] = 8;\n"
                       "    r[2] = 9;\n"
                       "    return r;\n"
                       "  endfunction\n"
                       "  function automatic void fill(output int x[int]);\n"
                       "    x[4] = 4;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    wait (aa.num() == 1);\n"
                       "    $display(\"copy %0t\", $time);\n"
                       "    wait (aa.num() == 3);\n"
                       "    $display(\"pattern %0t\", $time);\n"
                       "    wait (aa.num() == 2);\n"
                       "    $display(\"result %0t\", $time);\n"
                       "    wait (h.p.num() == 1);\n"
                       "    $display(\"property %0t\", $time);\n"
                       "    wait (C::s.num() == 1);\n"
                       "    $display(\"static %0t\", $time);\n"
                       "    wait (C::s.exists(4));\n"
                       "    $display(\"output %0t\", $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 aa = bb;\n"
                       "    #1 aa = '{1: 1, 2: 2, 3: 3};\n"
                       "    #1 aa = two();\n"
                       "    #1 h.p = bb;\n"
                       "    #1 C::s = bb;\n"
                       "    #1 fill(C::s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "copy 1\npattern 2\nresult 3\nproperty 4\nstatic 5\n"
            "output 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
