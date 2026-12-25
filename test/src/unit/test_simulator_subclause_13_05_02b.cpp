#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>
#include <utility>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(PassByRef, RefFormalOfAClassStaticMethodWritesTheCallersHandle) {
  auto val = RunAndGet(
      "class Q;\n"
      "  int n = 3;\n"
      "  function int size(); return n; endfunction\n"
      "endclass\n"
      "class C;\n"
      "  static function void m_get_q(ref Q q, input int obj);\n"
      "    q = new;\n"
      "  endfunction\n"
      "  static function void m_get_q_out(output Q q, input int obj);\n"
      "    q = new;\n"
      "  endfunction\n"
      "  static function int get_first();\n"
      "    Q q;\n"
      "    m_get_q(q, 0);\n"
      "    return q.size();\n"
      "  endfunction\n"
      "  static function int get_first_out();\n"
      "    Q q;\n"
      "    m_get_q_out(q, 0);\n"
      "    return q.size();\n"
      "  endfunction\n"
      "endclass\n"
      "function automatic void mod_get_q(ref Q q);\n"
      "  q = new;\n"
      "endfunction\n"
      "module t;\n"
      "  int res;\n"
      "  initial begin\n"
      "    Q q;\n"
      "    mod_get_q(q);\n"
      "    res = C::get_first() * 100 + C::get_first_out() * 10 +\n"
      "          (q == null ? 0 : q.size());\n"
      "  end\n"
      "endmodule\n",
      "res");
  EXPECT_EQ(val, 333u);
}

TEST(PassByRef, RefFormalOfAStaticLifetimeModuleFunctionIsReported) {
  SimFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int v;\n"
      "  function static void get_q(ref int q);\n"
      "    q = 7;\n"
      "  endfunction\n"
      "  initial get_q(v);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "ref argument 'q' not allowed in static subroutine 'get_q'",
                    3, "13.5.2"));
}

TEST(PassByRef, ClassStaticMethodWithARefFormalKeepsAutomaticLocals) {
  auto val = RunAndGet(
      "class C;\n"
      "  static function int fact(int n);\n"
      "    int acc;\n"
      "    acc = n;\n"
      "    if (n > 1) acc = acc * fact(n - 1);\n"
      "    return acc;\n"
      "  endfunction\n"
      "  static function void add(ref int r, input int n);\n"
      "    int v;\n"
      "    v = v + n;\n"
      "    r = r + v;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int res;\n"
      "  int s;\n"
      "  initial begin\n"
      "    s = 0;\n"
      "    C::add(s, 5);\n"
      "    C::add(s, 5);\n"
      "    res = C::fact(4) * 100 + s;\n"
      "  end\n"
      "endmodule\n",
      "res");
  EXPECT_EQ(val, 2410u);
}

TEST(PassByRef, QueuePropertyActualIsTheObjectsQueue) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C; int q[$];\n"
      "    task grow(); feed(q); endtask\n"
      "  endclass\n"
      "  task automatic feed(ref int q[$]);\n"
      "    q.push_back(1); #10; q.push_back(2);\n"
      "  endtask\n"
      "  C h, g;\n"
      "  initial begin\n"
      "    h = new; g = new;\n"
      "    fork feed(h.q); g.grow(); join_none\n"
      "    #5 $display(\"%0d %0d\", h.q.size(), g.q.size());\n"
      "    #10 $display(\"%0d %0d %0d\", h.q.size(), h.q[0] + h.q[1],\n"
      "                 g.q.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1\n2 3 2\n");
}

TEST(PassByRef, RefFormalOfAClassPropertyIsWrittenInPlace) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int k; int arr[3]; endclass\n"
      "module t;\n"
      "  task automatic w(ref int v); v = 1; #2 v += 1; endtask\n"
      "  initial begin\n"
      "    automatic C c = new;\n"
      "    fork\n"
      "      w(c.k);\n"
      "      w(c.arr[1]);\n"
      "      begin #1 $write(\"%0d %0d \", c.k, c.arr[1]); c.k += 10; end\n"
      "    join\n"
      "    $display(\"%0d %0d\", c.k, c.arr[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1 12 2\n");
}

TEST(PassByRef, ACallerAndATaskSeeEachOthersWritesDuringTheCall) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  int x;\n"
                       "  task automatic t(ref int r);\n"
                       "    #5 $display(\"%0t in %0d\", $time, r);\n"
                       "    r = 7;\n"
                       "    #5 $display(\"%0t in %0d\", $time, r);\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    x = 1;\n"
                       "    fork\n"
                       "      t(x);\n"
                       "    join_none\n"
                       "    #2 x = 3;\n"
                       "    #4 $display(\"%0t out %0d\", $time, x);\n"
                       "    x = 8;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 in 3\n6 out 7\n10 in 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, TheClauseExamplesCallByReferenceAsByValue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  byte packet1[1000:1];\n"
                 "  byte d [];\n"
                 "  function automatic int crc(ref byte packet [1000:1]);\n"
                 "    for(int j= 1; j <= 1000; j++) begin\n"
                 "      crc ^= packet[j];\n"
                 "    end\n"
                 "  endfunction\n"
                 "  task automatic show ( const ref byte data [] );\n"
                 "    for ( int j = 0; j < data.size ; j++ )\n"
                 "      $display( data[j] );\n"
                 "  endtask\n"
                 "  initial begin\n"
                 "    int k;\n"
                 "    for (int j = 1; j <= 1000; j++) packet1[j] = j;\n"
                 "    packet1[3] = 0;\n"
                 "    k = 0;\n"
                 "    k = crc(packet1);\n"
                 "    $display(\"%0d\", k);\n"
                 "    d = '{5, -2};\n"
                 "    show(d);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "-21\n   5\n  -2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

std::string OutdatedRefSrc(const std::string& callee,
                           const std::string& calls) {
  return "module m;\n"
         "  int aa [int];\n"
         "  int ab [int];\n"
         "  int ag [int];\n"
         "  int da [];\n"
         "  int db [];\n"
         "  int dc [];\n"
         "  int dd [];\n"
         "  int de [];\n" +
         callee +
         "  initial begin\n"
         "    aa[1] = 1;\n"
         "    ab[1] = 1;\n"
         "    ag[1] = 1;\n"
         "    da = '{1, 2};\n"
         "    db = '{1, 2};\n"
         "    dc = '{1, 2};\n"
         "    dd = '{1, 2};\n"
         "    de = '{1, 2};\n" +
         calls +
         "    $display(\"%0d %0d %0d %0d\", aa.exists(1), aa.num(), "
         "ab.exists(1), ab.num());\n"
         "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", da[0], da.size(), "
         "db[0], dc.size(), dd[0], dd[1], ag[1], de[0]);\n"
         "  end\n"
         "endmodule\n";
}

std::string OutdatingBody(const std::string& kind, const std::string& ret) {
  return "  " + kind + " automatic " + ret +
         "w(ref int r, input int k);\n"
         "    case (k)\n"
         "      0: aa.delete(1);\n"
         "      1: ab.delete();\n"
         "      2: da = new[4];\n"
         "      3: db = new[2](db);\n"
         "      4: dc.delete();\n"
         "      5: dd = '{7, 8};\n"
         "      6: ag[5] = 1;\n"
         "      7: de[1] = 3;\n"
         "    endcase\n"
         "    r = 99;\n"
         "  end" +
         kind + "\n";
}

constexpr const char* kOutdatingCalls =
    "    w(aa[1], 0);\n"
    "    w(ab[1], 1);\n"
    "    w(da[0], 2);\n"
    "    w(db[0], 3);\n"
    "    w(dc[0], 4);\n"
    "    w(dd[0], 5);\n"
    "    w(ag[1], 6);\n"
    "    w(de[0], 7);\n";

TEST(PassByRef, AWriteThroughAnOutdatedDynamicArrayElementIsNotSeen) {
  for (const auto& [kKind, kRet] :
       {std::pair<const char*, const char*>{"task", ""},
        std::pair<const char*, const char*>{"function", "void "}}) {
    SimFixture f;
    std::string out = RunCapture(
        OutdatedRefSrc(OutdatingBody(kKind, kRet), kOutdatingCalls), f);
    EXPECT_EQ(out.substr(out.find('\n') + 1), "0 4 1 0 7 8 99 99\n") << kKind;
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(PassByRef, DISABLED_AWriteThroughADeletedAssocElementLeavesItDeleted) {
  for (const auto& [kKind, kRet] :
       {std::pair<const char*, const char*>{"task", ""},
        std::pair<const char*, const char*>{"function", "void "}}) {
    SimFixture f;
    std::string out = RunCapture(
        OutdatedRefSrc(OutdatingBody(kKind, kRet), kOutdatingCalls), f);
    EXPECT_EQ(out.substr(0, out.find('\n') + 1), "0 0 0 0\n") << kKind;
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

std::string OutdatingMethodSrc(const std::string& assoc_line,
                               const std::string& dynamic_line) {
  return "class C;\n"
         "  int pa [int];\n"
         "  int pd [];\n"
         "  task w(ref int r, input int k);\n"
         "    if (k == 0) " +
         assoc_line + "\n    else " + dynamic_line +
         "\n"
         "    r = 99;\n"
         "  endtask\n"
         "endclass\n"
         "module m;\n"
         "  C o = new();\n"
         "  initial begin\n"
         "    o.pa[1] = 1;\n"
         "    o.pd = '{1, 2};\n"
         "    o.w(o.pa[1], 0);\n"
         "    o.w(o.pd[0], 1);\n"
         "    $display(\"%0d %0d %0d %0d %0d\", o.pa.exists(1), o.pa.num(), "
         "(o.pa.exists(1) ? o.pa[1] : -1), o.pd[0], o.pd.size());\n"
         "  end\n"
         "endmodule\n";
}

TEST(PassByRef, AMethodsWriteThroughALivePropertyElementIsSeen) {
  SimFixture f;
  EXPECT_EQ(RunCapture(OutdatingMethodSrc("pa[2] = 5;", "pd[1] = 3;"), f),
            "1 2 99 99 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef,
     DISABLED_AMethodsWriteThroughAnOutdatedPropertyElementIsNotSeen) {
  SimFixture f;
  EXPECT_EQ(RunCapture(OutdatingMethodSrc("pa.delete(1);", "pd = new[3];"), f),
            "0 0 -1 0 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, AMethodCallSeesTheHandleARefFormalGaveThePropertyAtOnce) {
  EXPECT_EQ(RunAndGet("class S;\n"
                      "  int v;\n"
                      "  function new(int v); this.v = v; endfunction\n"
                      "  function int k(); return v; endfunction\n"
                      "endclass\n"
                      "class D;\n"
                      "  S h = new(1);\n"
                      "  S other = new(2);\n"
                      "  int seen;\n"
                      "  function automatic void put(ref S x);\n"
                      "    seen = h.k() * 10;\n"
                      "    x = other;\n"
                      "    seen += h.k();\n"
                      "  endfunction\n"
                      "  function void run(); put(this.h); endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int r;\n"
                      "  D d = new;\n"
                      "  initial begin\n"
                      "    d.run();\n"
                      "    r = d.seen;\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            12u);
}

TEST(PassByRef, AStringPropertyOrElementIsReachedByCharacterAndByLength) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class K;\n  string ks = \"AB\";\nendclass\n"
                       "module t;\n"
                       "  K k = new;\n"
                       "  string q[$], aa[int];\n"
                       "  function automatic void poke(ref string r);\n"
                       "    $display(\"%0d\", r[1]);\n"
                       "    r[0] = \"Z\";\n"
                       "  endfunction\n"
                       "  function automatic void grow(ref string r);\n"
                       "    r = \"longer\";\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    q.push_back(\"CD\");\n"
                       "    aa[3] = \"EF\";\n"
                       "    poke(k.ks);\n"
                       "    poke(q[0]);\n"
                       "    poke(aa[3]);\n"
                       "    $display(\"%s %s %s\", k.ks, q[0], aa[3]);\n"
                       "    grow(k.ks);\n"
                       "    grow(q[0]);\n"
                       "    grow(aa[3]);\n"
                       "    $display(\"%s %s %s\", k.ks, q[0], aa[3]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "66\n68\n70\nZB ZD ZF\nlonger longer longer\n");
}

TEST(PassByRef, ARefFormalLeftToItsDefaultSharesTheDefaultsVariable) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int g = 1;\n"
          "  int arr[3] = '{10, 20, 30};\n"
          "  task automatic set(ref int r = g, input int n);\n"
          "    r = n;\n"
          "    #2 $display(\"%0d\", r);\n"
          "  endtask\n"
          "  task automatic elem(ref int r = arr[1]); r = r + 1; #2; endtask\n"
          "  function automatic int see(const ref int r = g); return r; "
          "endfunction\n"
          "  initial begin\n"
          "    automatic int here = 90;\n"
          "    fork\n"
          "      set(, 5);\n"
          "      begin\n"
          "        #1 $display(\"%0d\", g);\n"
          "        g = 6;\n"
          "      end\n"
          "    join\n"
          "    fork\n"
          "      elem();\n"
          "      #1 $display(\"%0d\", arr[1]);\n"
          "    join\n"
          "    $display(\"%0d %0d\", see(), see(here));\n"
          "    set(here, 8);\n"
          "    $display(\"%0d %0d\", here, g);\n"
          "  end\n"
          "endmodule\n",
          f),
      "5\n6\n21\n6 90\n8\n8 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, ARefDefaultIsFoundWhereTheSubroutineIsDeclared) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  int g = 1;\n"
          "  function automatic void up(ref int r = g); r = r + 1; "
          "endfunction\n"
          "endpackage\n"
          "class C;\n"
          "  int g = 10;\n"
          "  static int s = 20;\n"
          "  function automatic void up(ref int r = g); r = r + 1; "
          "endfunction\n"
          "  static function automatic void sup(ref int r = s); r = r + 1; "
          "endfunction\n"
          "endclass\n"
          "module t;\n"
          "  C c = new;\n"
          "  initial begin\n"
          "    automatic int g = 50, s = 60;\n"
          "    p::up();\n"
          "    c.up();\n"
          "    C::sup();\n"
          "    $display(\"%0d %0d %0d %0d %0d\", p::g, c.g, C::s, g, s);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 11 21 50 60\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, AnElementOfACallersLocalArrayIsPassedByReference) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  function automatic void up(ref int r); r = r + 1; endfunction\n"
          "  static function automatic void sup(ref int r); r = r + 2; "
          "endfunction\n"
          "  task automatic late(ref int r); #1 r = r + 4; endtask\n"
          "endclass\n"
          "module t;\n"
          "  C c = new;\n"
          "  function automatic void plain(ref int r); r = r + 8; endfunction\n"
          "  function automatic int run();\n"
          "    int q[$] = '{10, 20};\n"
          "    int a[string];\n"
          "    a[\"k\"] = 30;\n"
          "    plain(q[0]); c.up(q[0]); C::sup(q[0]);\n"
          "    plain(a[\"k\"]); c.up(a[\"k\"]); C::sup(a[\"k\"]);\n"
          "    c.up(a[\"new\"]);\n"
          "    $display(\"%0d %0d %0d %0d\", q[0], q[1], a[\"k\"], "
          "a[\"new\"]);\n"
          "    return a.num();\n"
          "  endfunction\n"
          "  initial begin\n"
          "    automatic int q[$] = '{1};\n"
          "    $display(\"%0d\", run());\n"
          "    c.late(q[0]);\n"
          "    $display(\"%0d\", q[0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "21 20 41 1\n2\n5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, APropertyNamedBareInAMethodIsPassedByReference) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B;\n"
          "  int x = 1;\n"
          "  task automatic bump(ref int r);\n"
          "    r = r + 10;\n"
          "    #2 r = r + 10;\n"
          "  endtask\n"
          "  function automatic void up(ref int r); r = r + 1; endfunction\n"
          "  function void base(); up(x); endfunction\n"
          "endclass\n"
          "class C extends B;\n"
          "  int x = 2, y = 3;\n"
          "  static int s = 4;\n"
          "  task run(); bump(x); endtask\n"
          "  task runy(); bump(y); endtask\n"
          "  function void both(); up(s); endfunction\n"
          "  static function void shared(C c); c.up(s); endfunction\n"
          "endclass\n"
          "module t;\n"
          "  int x = 70, y = 80, s = 90;\n"
          "  C c = new;\n"
          "  B b = c;\n"
          "  initial begin\n"
          "    fork\n"
          "      c.run();\n"
          "      c.runy();\n"
          "      #1 $display(\"%0d %0d\", c.x, c.y);\n"
          "    join\n"
          "    $display(\"%0d %0d %0d\", c.x, c.y, b.x);\n"
          "    c.base();\n"
          "    $display(\"%0d %0d\", c.x, b.x);\n"
          "    c.both();\n"
          "    C::shared(c);\n"
          "    $display(\"%0d\", C::s);\n"
          "    $display(\"%0d %0d %0d\", x, y, s);\n"
          "  end\n"
          "endmodule\n",
          f),
      "12 13\n22 23 1\n22 2\n6\n70 80 90\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kHiddenPropertyClasses =
    "class B;\n"
    "  int x = 1;\n"
    "  task bump(ref int r);\n"
    "    r = r + 10;\n"
    "    #2 r = r + 10;\n"
    "  endtask\n"
    "  task left(ref int r = x);\n"
    "    r = r + 10;\n"
    "    #2 r = r + 10;\n"
    "  endtask\n"
    "  task bare(); bump(x); endtask\n"
    "  task own(); bump(this.x); endtask\n"
    "endclass\n"
    "class M extends B;\n"
    "endclass\n"
    "class C extends M;\n"
    "  int x = 2;\n"
    "  task above(); bump(super.x); endtask\n"
    "endclass\n";

TEST(PassByRef, APropertyADerivedClassHidesIsPassedByReference) {
  for (std::string_view call :
       {"c.bare()", "c.own()", "c.left()", "c.above()", "b.bump(b.x)"}) {
    SCOPED_TRACE(call);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format("{}"
                                     "module t;\n"
                                     "  C c = new;\n"
                                     "  B b = c;\n"
                                     "  initial begin\n"
                                     "    fork\n"
                                     "      {};\n"
                                     "      begin\n"
                                     "        #1 $display(\"%0d %0d\", b.x, "
                                     "c.x);\n"
                                     "        b.x = 50;\n"
                                     "      end\n"
                                     "    join\n"
                                     "    $display(\"%0d %0d\", b.x, c.x);\n"
                                     "    b.x = 7;\n"
                                     "    $display(\"%0d %0d\", b.x, c.x);\n"
                                     "  end\n"
                                     "endmodule\n",
                                     kHiddenPropertyClasses, call),
                         f),
              "11 2\n60 2\n7 2\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(PassByRef, AHiddenPropertyAndTheOneHidingItArePassedAtOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::format("{}"
                                   "module t;\n"
                                   "  C c = new;\n"
                                   "  B b = c;\n"
                                   "  initial begin\n"
                                   "    fork\n"
                                   "      b.bump(b.x);\n"
                                   "      c.bump(c.x);\n"
                                   "      begin\n"
                                   "        #1 $display(\"%0d %0d\", b.x, "
                                   "c.x);\n"
                                   "        c.x = 30;\n"
                                   "      end\n"
                                   "    join\n"
                                   "    $display(\"%0d %0d\", b.x, c.x);\n"
                                   "  end\n"
                                   "endmodule\n",
                                   kHiddenPropertyClasses),
                       f),
            "11 12\n21 40\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, ABareEventPropertyLeavesTheModulesEventAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  event e;\n"
                       "  task automatic poke(ref event x); ->x; endtask\n"
                       "  task run(); poke(e); endtask\n"
                       "endclass\n"
                       "module t;\n"
                       "  event e;\n"
                       "  C c = new;\n"
                       "  int hit;\n"
                       "  initial begin\n"
                       "    fork begin @(e); hit = hit + 1; end join_none\n"
                       "    #1 c.run();\n"
                       "    #1 $display(\"%0d\", hit);\n"
                       "    ->e;\n"
                       "    #1 $display(\"%0d\", hit);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, ALocalQueueIsSharedWithAFormalOfANamedQueueType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int q_t[$];\n"
                       "  function automatic void grow(ref q_t q); "
                       "q.push_back(3); endfunction\n"
                       "  initial begin\n"
                       "    automatic int mine[$] = '{1, 2};\n"
                       "    grow(mine);\n"
                       "    $display(\"%0d %0d\", mine.size(), mine[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, ARefDefaultNamingAStructureMemberWritesTheMember) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { int a; int b; } st_t;\n"
                 "  st_t st = '{4, 5};\n"
                 "  function automatic void up(ref int r = st.b); r = r + 1; "
                 "endfunction\n"
                 "  initial begin\n"
                 "    begin\n"
                 "      automatic st_t st = '{70, 80};\n"
                 "      up();\n"
                 "      up(st.a);\n"
                 "      $display(\"%0d %0d\", st.a, st.b);\n"
                 "    end\n"
                 "    $display(\"%0d %0d\", st.a, st.b);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "71 80\n4 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, AnArrayOfTwoDimensionsIsPassedByReference) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int m[2][3];\n"
                 "  int d[1:0][3:2];\n"
                 "  function automatic void set(ref int a[2][3]);\n"
                 "    a[1][2] = 7;\n"
                 "    a[0][1] = a[1][2] + 1;\n"
                 "  endfunction\n"
                 "  function automatic int total(const ref int a[2][3]);\n"
                 "    total = 0;\n"
                 "    foreach (a[i, j]) total += a[i][j];\n"
                 "  endfunction\n"
                 "  task automatic late(ref int a[1:0][3:2]);\n"
                 "    a[1][3] = 5;\n"
                 "    #2 a[0][2] = a[1][2] + 1;\n"
                 "  endtask\n"
                 "  initial begin\n"
                 "    automatic int own[2][3];\n"
                 "    set(m);\n"
                 "    set(own);\n"
                 "    $display(\"%0d %0d %0d\", m[1][2], m[0][1], m[0][0]);\n"
                 "    $display(\"%0d %0d\", total(m), own[0][1]);\n"
                 "    fork\n"
                 "      late(d);\n"
                 "      begin\n"
                 "        #1 $display(\"%0d\", d[1][3]);\n"
                 "        d[1][2] = 40;\n"
                 "      end\n"
                 "    join\n"
                 "    $display(\"%0d\", d[0][2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "7 8 0\n15 8\n5\n41\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, ElementsHeldByTwoWaitingTasksAreEachWrittenBack) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int q [$] = '{0, 0};\n"
                 "  int a [int] = '{1: 0, 2: 0};\n"
                 "  task automatic add(ref int r, input int d1, d2);\n"
                 "    #d1 r = r + 1;\n"
                 "    #d2 r = r + 1;\n"
                 "  endtask\n"
                 "  initial begin\n"
                 "    fork\n"
                 "      add(q[0], 1, 1);\n"
                 "      add(q[1], 1, 3);\n"
                 "    join\n"
                 "    fork\n"
                 "      add(a[1], 1, 1);\n"
                 "      add(a[2], 1, 3);\n"
                 "    join\n"
                 "    $display(\"%0d %0d %0d %0d\", q[0], q[1], a[1], a[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 2 2 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, AnElementOfAnArrayFormalReachesTheObjectItHolds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C; int v; endclass\n"
          "  class H; C q [$]; endclass\n"
          "  C q [$], aa [int], fa [2];\n"
          "  C x, y, z;\n"
          "  H h;\n"
          "  int r;\n"
          "  task automatic of_queue(ref C a [$]);\n"
          "    a[0].v = 5; a[1] = new; a[1].v = 6;\n"
          "    #1 a[1].v += 10;\n"
          "  endtask\n"
          "  function automatic int of_keys(ref C a [int]);\n"
          "    a[3].v = 7;\n"
          "    return a[3].v + 1;\n"
          "  endfunction\n"
          "  function automatic int of_fixed(ref C a [2]);\n"
          "    a[1].v = 8;\n"
          "    return a[0].v + a[1].v;\n"
          "  endfunction\n"
          "  function automatic void of_property(ref C a [$]);\n"
          "    a[0].v = 9;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    x = new; y = new; z = new; h = new;\n"
          "    q.push_back(x); q.push_back(y); aa[3] = z;\n"
          "    fa[0] = x; fa[1] = y; h.q.push_back(z);\n"
          "    of_queue(q); $display(\"%0d %0d %0d\", x.v, y.v, q[1].v);\n"
          "    r = of_keys(aa); $display(\"%0d %0d\", r, z.v);\n"
          "    r = of_fixed(fa); $display(\"%0d %0d\", r, y.v);\n"
          "    of_property(h.q); $display(\"%0d\", z.v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "5 0 16\n8 7\n13 8\n9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kTypedRefFormals =
    "  typedef enum {RED, GREEN, BLUE} color_t;\n"
    "  class B; int v = 1; endclass\n"
    "  class D extends B; int v = 2; endclass\n"
    "  class K;\n"
    "    int i = -1; real r = 1.5; color_t c = RED; B b;\n"
    "  endclass\n"
    "  function automatic bit negative(ref int x); return x < 0; endfunction\n"
    "  function automatic bit cleared(ref int x);\n"
    "    x = 'x;\n"
    "    return x === 0;\n"
    "  endfunction\n"
    "  function automatic void halved(ref real x);\n"
    "    x = 5;\n"
    "    x = x / 2;\n"
    "  endfunction\n"
    "  function automatic string named(ref color_t x);\n"
    "    x = BLUE;\n"
    "    return x.name();\n"
    "  endfunction\n"
    "  function automatic int inherited(ref B x); return x.v; endfunction\n"
    "  D d = new;\n"
    "  K k = new;\n";

struct RefActuals {
  std::string_view declared;
  std::string_view opening;
  std::string_view closing;
};

constexpr RefActuals kTypedRefActuals[] = {
    {.declared = "  int i [$] = '{-1}; real r [$] = '{1.5};\n"
                 "  color_t c [$] = '{RED}; B b [$];\n"
                 "  initial b.push_back(d);\n",
     .opening = "",
     .closing = "[0]"},
    {.declared = "  int i [] = '{-1}; real r [] = '{1.5};\n"
                 "  color_t c [] = '{RED}; B b [];\n"
                 "  initial begin b = new[1]; b[0] = d; end\n",
     .opening = "",
     .closing = "[0]"},
    {.declared = "  int i [string] = '{\"k\": -1};\n"
                 "  real r [string] = '{\"k\": 1.5};\n"
                 "  color_t c [string] = '{\"k\": RED}; B b [string];\n"
                 "  initial b[\"k\"] = d;\n",
     .opening = "",
     .closing = "[\"k\"]"},
    {.declared = "  int i [2] = '{0, -1}; real r [2] = '{0.5, 1.5};\n"
                 "  color_t c [2]; B b [2];\n"
                 "  initial b[1] = d;\n",
     .opening = "",
     .closing = "[1]"},
    {.declared = "  initial k.b = d;\n", .opening = "k.", .closing = ""},
};

TEST(PassByRef, AFormalKeepsItsDeclaredTypeWhateverStorageItSharesWith) {
  for (const RefActuals& at : kTypedRefActuals) {
    const std::string kDesign = std::format(
        "module t;\n{0}{1}"
        "  initial begin\n"
        "    #1 $display(\"%b\", negative({2}i{3}));\n"
        "    $display(\"%b\", cleared({2}i{3}));\n"
        "    $display(\"%0d\", {2}i{3});\n"
        "    halved({2}r{3}); $display(\"%g\", {2}r{3});\n"
        "    $display(\"%s\", named(.x({2}c{3})));\n"
        "    $display(\"%0d\", {2}c{3});\n"
        "    $display(\"%0d\", inherited({2}b{3}));\n"
        "  end\n"
        "endmodule\n",
        kTypedRefFormals, at.declared, at.opening, at.closing);
    SCOPED_TRACE(kDesign);
    SimFixture f;
    EXPECT_EQ(RunCapture(kDesign, f), "1\n1\n0\n2.5\nBLUE\n2\n1\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(PassByRef, ARefFormalOfAQueuePropertyIsPassedOnToOneOfATypeParameter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef int q_t [$];\n"
                       "class Adder #(type T);\n"
                       "  static function void add(ref T to);\n"
                       "    to.push_back(3);\n"
                       "  endfunction\n"
                       "endclass\n"
                       "class Keeper;\n"
                       "  int kept [$] = '{1, 2};\n"
                       "endclass\n"
                       "module t;\n"
                       "  function automatic void relay(ref int q [$]);\n"
                       "    Adder#(q_t)::add(q);\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    automatic Keeper k = new;\n"
                       "    relay(k.kept);\n"
                       "    $display(\"%0d %0d\", k.kept.size(), k.kept[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 3\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(PassByRef, ARefDefaultOfAPackagesTaskIsSharedWhileTheTaskWaits) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  int g = 1;\n"
                       "  task automatic late(ref int r = g, input int n);\n"
                       "    r = n;\n"
                       "    #2 $display(\"%0d\", r);\n"
                       "    r = r + 1;\n"
                       "  endtask\n"
                       "endpackage\n"
                       "module t;\n"
                       "  initial begin\n"
                       "    automatic int g = 50;\n"
                       "    fork\n"
                       "      p::late(, 5);\n"
                       "      begin\n"
                       "        #1 $display(\"%0d %0d\", p::g, g);\n"
                       "        p::g = 6;\n"
                       "      end\n"
                       "    join\n"
                       "    $display(\"%0d %0d\", p::g, g);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 50\n"
            "6\n"
            "7 50\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PassByRef, ANestedClassPassesTheStaticPropertyOfItsContainingClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Outer;\n"
                       "  static int n = 1;\n"
                       "  class Inner;\n"
                       "    function automatic void add(ref int r);\n"
                       "      r = r + 5;\n"
                       "    endfunction\n"
                       "    function void run(); add(n); endfunction\n"
                       "  endclass\n"
                       "endclass\n"
                       "module t;\n"
                       "  int n = 40;\n"
                       "  Outer::Inner i = new;\n"
                       "  initial begin\n"
                       "    i.run();\n"
                       "    $display(\"%0d %0d\", Outer::n, n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "6 40\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
