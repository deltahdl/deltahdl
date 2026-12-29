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

TEST(AssocArrayInitializer, AnArrayDeclaredOutsideAProcedureTakesEveryEntry) {
  SimFixture f;
  auto out = RunCapture(
      "package pk;\n"
      "  localparam int S [string] = '{\"a\": 1, \"b\": 2};\n"
      "  localparam int T [string] = S;\n"
      "  int v [string] = S;\n"
      "endpackage\n"
      "interface ifc;\n"
      "  localparam int S [string] = '{\"a\": 3, \"b\": 4};\n"
      "  localparam int T [string] = S;\n"
      "  int v [string] = S;\n"
      "endinterface\n"
      "module t;\n"
      "  localparam int S [string] = '{\"a\": 5, \"b\": 6, \"c\": 7};\n"
      "  localparam int T [string] = S;\n"
      "  int v [string] = S;\n"
      "  ifc i();\n"
      "  if (1) begin : g\n"
      "    localparam int S [string] = '{\"b\": 8};\n"
      "    localparam int T [string] = S;\n"
      "    int v [string] = S;\n"
      "    initial #1 $display(\"%0d %0d %0d %0d %0d %0d\", S[\"b\"], S.num(), "
      "T[\"b\"],\n"
      "                        T.num(), v[\"b\"], v.num());\n"
      "  end\n"
      "  initial begin\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", pk::S[\"b\"], pk::S.num(), "
      "pk::T[\"b\"],\n"
      "             pk::T.num(), pk::v[\"b\"], pk::v.num());\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", i.S[\"b\"], i.S.num(), "
      "i.T[\"b\"],\n"
      "             i.T.num(), i.v[\"b\"], i.v.num());\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", S[\"b\"], S.num(), T[\"b\"], "
      "T.num(),\n"
      "             v[\"b\"], v.num());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2 2 2 2 2 2\n"
            "4 2 4 2 4 2\n"
            "6 3 6 3 6 3\n"
            "8 1 8 1 8 1\n");
}

TEST(AssocArrayInitializer, AProgramsArrayTakesEveryEntry) {
  SimFixture f;
  auto out = RunCapture(
      "program p;\n"
      "  localparam int S [string] = '{\"a\": 3, \"b\": 4};\n"
      "  localparam int T [string] = S;\n"
      "  int v [string] = S;\n"
      "  initial $display(\"%0d %0d %0d %0d\", T[\"b\"], T.num(), v[\"b\"], "
      "v.num());\n"
      "endprogram\n"
      "module t;\n"
      "  p u();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out, "4 2 4 2\n");
}

TEST(AssocArrayInitializer, AClassMemberTakesEveryEntry) {
  SimFixture f;
  auto out = RunCapture(
      "class C #(parameter int H [string] = '{\"b\": 2});\n"
      "  parameter int P [string] = '{\"a\": 7, \"b\": 8};\n"
      "  parameter int R [string] = P;\n"
      "  static int s [string] = P;\n"
      "  int u [string] = P;\n"
      "  static function int entry();\n"
      "    return H[\"b\"];\n"
      "  endfunction\n"
      "  static function int count();\n"
      "    return H.num();\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  localparam int M [string] = '{\"a\": 5, \"b\": 6, \"c\": 9};\n"
      "  C#() c;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    $display(\"%0d %0d %0d %0d\", C#()::P[\"b\"], C#()::P.num(), "
      "C#()::R[\"b\"],\n"
      "             C#()::R.num());\n"
      "    $display(\"%0d %0d %0d %0d\", C#()::s[\"b\"], C#()::s.num(), "
      "c.u[\"b\"],\n"
      "             c.u.num());\n"
      "    $display(\"%0d %0d %0d %0d\", C#(.H(M))::entry(), "
      "C#(.H(M))::count(),\n"
      "             C#()::entry(), C#()::count());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "8 2 8 2\n"
            "8 2 8 2\n"
            "6 3 2 1\n");
}

TEST(AssocArrayInitializer, AVariableOfAProcedureTakesEveryEntry) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  localparam int S [string] = '{\"a\": 1, \"b\": 2};\n"
      "  int v [string] = '{\"a\": 3, \"b\": 4};\n"
      "  function int kept();\n"
      "    static int l [string] = S;\n"
      "    return l[\"b\"] * 10 + l.num();\n"
      "  endfunction\n"
      "  function automatic int fresh();\n"
      "    int l [string] = v;\n"
      "    return l[\"b\"] * 10 + l.num();\n"
      "  endfunction\n"
      "  task keep();\n"
      "    static int l [string] = S;\n"
      "    $display(\"%0d %0d\", l[\"b\"], l.num());\n"
      "  endtask\n"
      "  task automatic renew();\n"
      "    int l [string] = v;\n"
      "    $display(\"%0d %0d\", l[\"b\"], l.num());\n"
      "  endtask\n"
      "  initial begin\n"
      "    static int bs [string] = S;\n"
      "    automatic int ba [string] = v;\n"
      "    $display(\"%0d %0d %0d %0d\", bs[\"b\"], bs.num(), ba[\"b\"], "
      "ba.num());\n"
      "    $display(\"%0d %0d\", kept(), fresh());\n"
      "    keep();\n"
      "    renew();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2 2 4 2\n"
            "22 42\n"
            "2 2\n"
            "4 2\n");
}

TEST(AssocArrayInitializer, ASourceIsNamedThroughAScopeAnInstanceOrAHandle) {
  SimFixture f;
  auto out = RunCapture(
      "package pk;\n"
      "  localparam int S [string] = '{\"a\": 1, \"b\": 2};\n"
      "endpackage\n"
      "class C;\n"
      "  parameter int K [string] = '{\"b\": 4};\n"
      "  static int s [string] = '{\"b\": 5};\n"
      "  int p [string] = '{\"a\": 6, \"b\": 9, \"c\": 8};\n"
      "endclass\n"
      "module sub;\n"
      "  int v [string] = '{\"a\": 6, \"b\": 7};\n"
      "endmodule\n"
      "module t;\n"
      "  sub u();\n"
      "  C h;\n"
      "  int fp [string] = pk::S;\n"
      "  int fc [string] = C::K;\n"
      "  class D;\n"
      "    int s [string] = C::s;\n"
      "    int i [string] = u.v;\n"
      "    int p [string] = h.p;\n"
      "  endclass\n"
      "  D d;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    d = new;\n"
      "    $display(\"%0d %0d %0d %0d\", fp[\"b\"], fp.num(), fc[\"b\"], "
      "fc.num());\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", d.s[\"b\"], d.s.num(), "
      "d.i[\"b\"],\n"
      "             d.i.num(), d.p[\"b\"], d.p.num());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2 2 4 1\n"
            "5 1 7 2 9 3\n");
}

TEST(AssocArrayInitializer, EachIndexAndElementTypeIsCopied) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  localparam int I [int] = '{3: 30, -4: 40};\n"
      "  int i [int] = I;\n"
      "  localparam int W [*] = '{3: 30, 5: 50};\n"
      "  int w [*] = W;\n"
      "  localparam string N [int] = '{1: \"one\", 2: \"two\"};\n"
      "  string n [int] = N;\n"
      "  localparam real R [byte] = '{1: 1.5, 2: 2.5};\n"
      "  real r [byte] = R;\n"
      "  initial begin\n"
      "    $display(\"%0d %0d %0d\", i[-4], i[3], i.num());\n"
      "    $display(\"%0d %0d\", w[5], w.num());\n"
      "    $display(\"%s %0d\", n[2], n.num());\n"
      "    $display(\"%0.1f %0d\", r[1], r.num());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "40 30 2\n"
            "50 2\n"
            "two 2\n"
            "1.5 2\n");
}

TEST(AssocArrayInitializer, AWriteToTheSourceLeavesTheCopy) {
  SimFixture f;
  auto out = RunCapture(
      "class C;\n"
      "  static int s [string] = '{\"a\": 1, \"b\": 2};\n"
      "  int u [string] = s;\n"
      "endclass\n"
      "module t;\n"
      "  C c, d;\n"
      "  initial begin\n"
      "    automatic int l [string] = C::s;\n"
      "    c = new;\n"
      "    C::s[\"a\"] = 10;\n"
      "    C::s[\"c\"] = 3;\n"
      "    C::s.delete(\"b\");\n"
      "    d = new;\n"
      "    $display(\"%0d %0d %0d\", c.u[\"a\"], c.u[\"b\"], c.u.num());\n"
      "    $display(\"%0d %0d %0d\", d.u[\"a\"], d.u[\"c\"], d.u.num());\n"
      "    $display(\"%0d %0d %0d\", l[\"a\"], l[\"b\"], l.num());\n"
      "    d.u[\"a\"] = 50;\n"
      "    d.u.delete(\"c\");\n"
      "    $display(\"%0d %0d\", C::s[\"a\"], C::s.num());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "1 2 2\n"
            "10 3 2\n"
            "1 2 2\n"
            "10 2\n");
}

}  // namespace
