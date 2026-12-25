#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(UnnamedBlockScopeSim,
     AnUnnamedBlockOfEachKindOfSubroutineHidesTheBodysVariableOnlyWithinIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  task tk;\n"
                       "    static int x = 1;\n"
                       "    begin\n"
                       "      static int x = 2;\n"
                       "      $write(\"%0d\", x);\n"
                       "    end\n"
                       "    $display(\"%0d\", x);\n"
                       "  endtask\n"
                       "  task automatic ta;\n"
                       "    int x = 1;\n"
                       "    begin\n"
                       "      int x = 2;\n"
                       "      $write(\"%0d\", x);\n"
                       "    end\n"
                       "    $display(\"%0d\", x);\n"
                       "  endtask\n"
                       "  function int fn();\n"
                       "    static int x = 3;\n"
                       "    int r;\n"
                       "    begin\n"
                       "      static int x = 4;\n"
                       "      r = x;\n"
                       "    end\n"
                       "    return r * 10 + x;\n"
                       "  endfunction\n"
                       "  function automatic int fa();\n"
                       "    int x = 3;\n"
                       "    int r;\n"
                       "    begin\n"
                       "      int x = 4;\n"
                       "      r = x;\n"
                       "    end\n"
                       "    return r * 10 + x;\n"
                       "  endfunction\n"
                       "  function void fv();\n"
                       "    static int x = 5;\n"
                       "    begin\n"
                       "      static int x = 6;\n"
                       "      $write(\"%0d\", x);\n"
                       "    end\n"
                       "    $display(\"%0d\", x);\n"
                       "  endfunction\n"
                       "  task ti;\n"
                       "    int x;\n"
                       "    x = 7;\n"
                       "    begin\n"
                       "      int x;\n"
                       "      x = 8;\n"
                       "      $write(\"%0d\", x);\n"
                       "    end\n"
                       "    $display(\"%0d\", x);\n"
                       "  endtask\n"
                       "  function int fi();\n"
                       "    int x;\n"
                       "    int r;\n"
                       "    x = 7;\n"
                       "    begin\n"
                       "      int x;\n"
                       "      x = 9;\n"
                       "      r = x;\n"
                       "    end\n"
                       "    return r * 10 + x;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    tk();\n"
                       "    ta();\n"
                       "    $display(\"%0d\", fn());\n"
                       "    $display(\"%0d\", fa());\n"
                       "    fv();\n"
                       "    ti();\n"
                       "    $display(\"%0d\", fi());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "21\n21\n43\n43\n65\n87\n97\n");
}

TEST(
    UnnamedBlockScopeSim,
    AnUnnamedBlockOfASubroutineLeavesAFormalAModuleVariableAndAnAggregateAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int m = 7;\n"
                       "  task tk(input int a);\n"
                       "    begin\n"
                       "      int a;\n"
                       "      a = 9;\n"
                       "      $write(\"%0d\", a);\n"
                       "    end\n"
                       "    $display(\"%0d\", a);\n"
                       "  endtask\n"
                       "  function int fn(int a);\n"
                       "    int r;\n"
                       "    begin\n"
                       "      int a;\n"
                       "      a = 9;\n"
                       "      r = a;\n"
                       "    end\n"
                       "    return r * 10 + a;\n"
                       "  endfunction\n"
                       "  task tm;\n"
                       "    begin\n"
                       "      int m;\n"
                       "      m = 8;\n"
                       "      $write(\"%0d\", m);\n"
                       "    end\n"
                       "    $display(\"%0d\", m);\n"
                       "    m = 6;\n"
                       "  endtask\n"
                       "  task tn;\n"
                       "    static int x = 1;\n"
                       "    begin\n"
                       "      static int x = 2;\n"
                       "      begin\n"
                       "        static int x = 3;\n"
                       "        $write(\"%0d\", x);\n"
                       "      end\n"
                       "      $write(\"%0d\", x);\n"
                       "    end\n"
                       "    $display(\"%0d\", x);\n"
                       "  endtask\n"
                       "  function int fnn();\n"
                       "    int x, r;\n"
                       "    x = 1;\n"
                       "    begin\n"
                       "      int x;\n"
                       "      x = 2;\n"
                       "      begin\n"
                       "        int x;\n"
                       "        x = 3;\n"
                       "        r = x;\n"
                       "      end\n"
                       "      r = r * 10 + x;\n"
                       "    end\n"
                       "    return r * 10 + x;\n"
                       "  endfunction\n"
                       "  task tq;\n"
                       "    int q [$];\n"
                       "    int arr [2];\n"
                       "    q.push_back(1);\n"
                       "    begin\n"
                       "      int q [$];\n"
                       "      int arr [3];\n"
                       "      q.push_back(2);\n"
                       "      q.push_back(3);\n"
                       "      $write(\"%0d%0d\", q.size(), $size(arr));\n"
                       "    end\n"
                       "    $display(\"%0d%0d\", q.size(), $size(arr));\n"
                       "  endtask\n"
                       "  function int fq();\n"
                       "    int q [$];\n"
                       "    int arr [2];\n"
                       "    int r;\n"
                       "    q.push_back(1);\n"
                       "    begin\n"
                       "      int q [$];\n"
                       "      int arr [3];\n"
                       "      q.push_back(2);\n"
                       "      q.push_back(3);\n"
                       "      r = q.size() * 10 + $size(arr);\n"
                       "    end\n"
                       "    return r * 100 + q.size() * 10 + $size(arr);\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    tk(5);\n"
                       "    $display(\"%0d\", fn(5));\n"
                       "    tm();\n"
                       "    $display(\"%0d\", m);\n"
                       "    tn();\n"
                       "    $display(\"%0d\", fnn());\n"
                       "    tq();\n"
                       "    $display(\"%0d\", fq());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "95\n95\n87\n6\n321\n321\n2312\n2312\n");
}

TEST(UnnamedBlockScopeSim,
     AnUnnamedBlockOfASubroutineInEachPlaceLeavesThatPlacesVariable) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  int v = 1;\n"
                       "  function int f();\n"
                       "    int r;\n"
                       "    begin\n"
                       "      int v;\n"
                       "      v = 9;\n"
                       "      r = v;\n"
                       "    end\n"
                       "    return r * 10 + v;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "int cv = 2;\n"
                       "function int cf();\n"
                       "  int r;\n"
                       "  begin\n"
                       "    int cv;\n"
                       "    cv = 9;\n"
                       "    r = cv;\n"
                       "  end\n"
                       "  return r * 10 + cv;\n"
                       "endfunction\n"
                       "interface ifc;\n"
                       "  int v = 3;\n"
                       "  function int f();\n"
                       "    int r;\n"
                       "    begin\n"
                       "      int v;\n"
                       "      v = 9;\n"
                       "      r = v;\n"
                       "    end\n"
                       "    return r * 10 + v;\n"
                       "  endfunction\n"
                       "endinterface\n"
                       "class C;\n"
                       "  static int v = 5;\n"
                       "  static function int f();\n"
                       "    int r;\n"
                       "    begin\n"
                       "      int v;\n"
                       "      v = 9;\n"
                       "      r = v;\n"
                       "    end\n"
                       "    return r * 10 + v;\n"
                       "  endfunction\n"
                       "endclass\n"
                       "class D;\n"
                       "  int v = 6;\n"
                       "  task tk();\n"
                       "    begin\n"
                       "      int v;\n"
                       "      v = 9;\n"
                       "      $write(\"%0d\", v);\n"
                       "    end\n"
                       "    $display(\"%0d\", v);\n"
                       "  endtask\n"
                       "  function int f();\n"
                       "    int r;\n"
                       "    begin\n"
                       "      int v;\n"
                       "      v = 9;\n"
                       "      r = v;\n"
                       "    end\n"
                       "    return r * 10 + v;\n"
                       "  endfunction\n"
                       "endclass\n"
                       "program p;\n"
                       "  int v = 7;\n"
                       "  function int f();\n"
                       "    int r;\n"
                       "    begin\n"
                       "      int v;\n"
                       "      v = 9;\n"
                       "      r = v;\n"
                       "    end\n"
                       "    return r * 10 + v;\n"
                       "  endfunction\n"
                       "  initial #1 $display(\"%0d\", f());\n"
                       "endprogram\n"
                       "module t;\n"
                       "  ifc i();\n"
                       "  p q();\n"
                       "  D d;\n"
                       "  if (1) begin : g\n"
                       "    int v = 4;\n"
                       "    function int f();\n"
                       "      int r;\n"
                       "      begin\n"
                       "        int v;\n"
                       "        v = 9;\n"
                       "        r = v;\n"
                       "      end\n"
                       "      return r * 10 + v;\n"
                       "    endfunction\n"
                       "  end\n"
                       "  initial begin\n"
                       "    $display(\"%0d\", pk::f());\n"
                       "    $display(\"%0d\", cf());\n"
                       "    $display(\"%0d\", i.f());\n"
                       "    $display(\"%0d\", g.f());\n"
                       "    $display(\"%0d\", C::f());\n"
                       "    d = new;\n"
                       "    d.tk();\n"
                       "    $display(\"%0d\", d.f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "91\n92\n93\n94\n95\n96\n96\n97\n");
  SimFixture fc;
  EXPECT_EQ(RunCaptureThroughFinals(ElaborateSrc,
                                    "checker ck;\n"
                                    "  int v = 8;\n"
                                    "  function int f();\n"
                                    "    int r;\n"
                                    "    begin\n"
                                    "      int v;\n"
                                    "      v = 9;\n"
                                    "      r = v;\n"
                                    "    end\n"
                                    "    return r * 10 + v;\n"
                                    "  endfunction\n"
                                    "  final $display(\"%0d\", f());\n"
                                    "endchecker\n"
                                    "module t;\n"
                                    "  ck c();\n"
                                    "endmodule\n",
                                    fc),
            "98\n");
}

TEST(UnnamedBlockScopeSim,
     AStaticInitializerAfterABlockReadsItsOwnScopesVariable) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  static function int f();\n"
                       "    static int x = 6;\n"
                       "    begin : b\n"
                       "      static int x = 7;\n"
                       "    end\n"
                       "    begin\n"
                       "      static int y = x * 10;\n"
                       "      f = y;\n"
                       "    end\n"
                       "    begin\n"
                       "      static int x = 8;\n"
                       "    end\n"
                       "    begin\n"
                       "      static int z = x * 10;\n"
                       "      f = f * 100 + z;\n"
                       "    end\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  task tk;\n"
                       "    static int x = 2;\n"
                       "    begin : b\n"
                       "      static int x = 3;\n"
                       "    end\n"
                       "    begin\n"
                       "      static int y = x * 10;\n"
                       "      $write(\"%0d \", y);\n"
                       "    end\n"
                       "    begin\n"
                       "      static int x = 4;\n"
                       "    end\n"
                       "    begin\n"
                       "      static int z = x * 10;\n"
                       "      $display(\"%0d\", z);\n"
                       "    end\n"
                       "  endtask\n"
                       "  function int fn();\n"
                       "    static int x = 4;\n"
                       "    begin\n"
                       "      static int x = 5;\n"
                       "    end\n"
                       "    begin\n"
                       "      static int y = x * 10;\n"
                       "      return y;\n"
                       "    end\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    static int x = 1;\n"
                       "    begin : b\n"
                       "      static int x = 2;\n"
                       "    end\n"
                       "    begin\n"
                       "      static int y = x * 10;\n"
                       "      $write(\"%0d \", y);\n"
                       "    end\n"
                       "    begin\n"
                       "      static int x = 3;\n"
                       "    end\n"
                       "    begin\n"
                       "      static int z = x * 10;\n"
                       "      $write(\"%0d \", z);\n"
                       "    end\n"
                       "    fork\n"
                       "      static int x = 4;\n"
                       "    join\n"
                       "    begin\n"
                       "      static int w = x * 10;\n"
                       "      $display(\"%0d\", w);\n"
                       "    end\n"
                       "    tk();\n"
                       "    $display(\"%0d\", fn());\n"
                       "    $display(\"%0d\", C::f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "10 10 10\n20 20\n40\n6060\n");
}

struct LocalArrayScope {
  std::string_view items;
  std::string_view run;
};

constexpr LocalArrayScope kLocalArrayScopes[] = {
    {"function automatic void f(); int r [2]; r[0] = 9; r[1] = 8; endfunction",
     "f();"},
    {"function void f(); int r [2]; r[0] = 9; r[1] = 8; endfunction", "f();"},
    {"task automatic f(); int r [2]; #1 r[1] = 7; endtask", "f();"},
    {"task f(); int r [2]; #1 r[1] = 7; endtask", "f();"},
    {"class C; function void f(); int r [2]; r[0] = 5; endfunction endclass "
     "C c = new;",
     "c.f();"},
    {"if (1) begin : g function automatic void f(); int r [2]; r[0] = 5; "
     "endfunction end",
     "g.f();"},
    {"", "begin int r [2]; r[0] = 5; end"},
    {"", "begin : b int r [2]; r[0] = 5; end"},
    {"", "begin automatic int r [2]; r[0] = 5; end"},
    {"", "begin static int r [2] = '{7, 8}; r[0]++; end"},
    {"", "fork int r [2]; r[0] = 5; join"}};

TEST(LocalArraySim, AScopesArrayLeavesTheModulesLikeNamedArrayAlone) {
  for (const LocalArrayScope& scope : kLocalArrayScopes) {
    const std::string kSource = std::format(
        "module t;\n"
        "  int r [2] = '{{1, 2}};\n"
        "  {}\n"
        "  initial begin\n"
        "    {}\n"
        "    $display(\"%0d %0d\", r[0], r[1]);\n"
        "  end\n"
        "endmodule\n",
        scope.items, scope.run);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1 2\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(LocalArraySim, ATwoDimensionalLocalAndAPackagesLocalHideTheOuterArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  int r [2] = '{3, 4};\n"
                       "  function automatic void f();\n"
                       "    int r [2];\n"
                       "    r[0] = 5;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module t;\n"
                       "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
                       "  function automatic int g();\n"
                       "    int m [2][2];\n"
                       "    m[1][0] = 9;\n"
                       "    return m[1][0] + m[0][1];\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    p::f();\n"
                       "    $display(\"%0d %0d\", p::r[0], p::r[1]);\n"
                       "    $display(\"%0d\", g());\n"
                       "    $display(\"%0d %0d\", m[1][0], m[0][1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 4\n9\n3 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(LocalArraySim, ALocalHidesTheArrayOfTheUnitAndOfItsGenerateBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("int u [2] = '{1, 2};\n"
                       "function automatic void uf();\n"
                       "  int u [2];\n"
                       "  u[0] = 9;\n"
                       "endfunction\n"
                       "module t;\n"
                       "  if (1) begin : g\n"
                       "    int r [2] = '{3, 4};\n"
                       "    function automatic void f();\n"
                       "      int r [2];\n"
                       "      r[0] = 5;\n"
                       "    endfunction\n"
                       "    initial begin\n"
                       "      f();\n"
                       "      uf();\n"
                       "      $display(\"%0d %0d %0d %0d\", r[0], r[1], "
                       "u[0], u[1]);\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 4 1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(LocalArraySim, EachActivationOfAnAutomaticScopeHasItsOwnElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  function automatic int rec(int n);\n"
                       "    int a [1];\n"
                       "    a[0] = n;\n"
                       "    if (n > 0) void'(rec(n - 1));\n"
                       "    return a[0];\n"
                       "  endfunction\n"
                       "  function automatic int fresh();\n"
                       "    int a [2];\n"
                       "    logic [3:0] l [1];\n"
                       "    a[1] = a[1] + 1;\n"
                       "    if (l[0] !== 4'bxxxx) return 99;\n"
                       "    l[0] = 1;\n"
                       "    return a[1];\n"
                       "  endfunction\n"
                       "  task automatic tk(int n);\n"
                       "    int a [2];\n"
                       "    a[1] = n;\n"
                       "    #n $write(\"%0d \", a[1]);\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d\", rec(3), fresh(), "
                       "fresh());\n"
                       "    fork tk(1); tk(2); join\n"
                       "    for (int i = 1; i < 4; i++) begin\n"
                       "      automatic int a [1];\n"
                       "      a[0] = i;\n"
                       "      fork #(a[0]) $write(\"%0d \", a[0]); join_none\n"
                       "    end\n"
                       "    #5 $display;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 1 1\n1 2 1 2 3 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(LocalArraySim, AStaticArrayKeepsItsElementsBetweenEntries) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit go;\n"
                       "  function int s();\n"
                       "    int a [2];\n"
                       "    a[1] = a[1] + 1;\n"
                       "    return a[1];\n"
                       "  endfunction\n"
                       "  function automatic int sa();\n"
                       "    static int a [2] = '{5, 6};\n"
                       "    a[1] = a[1] + 1;\n"
                       "    return a[1];\n"
                       "  endfunction\n"
                       "  task automatic ts();\n"
                       "    static int m [2][2];\n"
                       "    m[1][0] = m[1][0] + 1;\n"
                       "    $write(\"%0d \", m[1][0]);\n"
                       "  endtask\n"
                       "  always @(go) begin\n"
                       "    int a [2];\n"
                       "    a[1] = a[1] + 1;\n"
                       "    $write(\"%0d \", a[1]);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    $write(\"%0d %0d \", s(), s());\n"
                       "    $write(\"%0d %0d \", sa(), sa());\n"
                       "    ts();\n"
                       "    ts();\n"
                       "    #1 go = 1;\n"
                       "    #1 go = 0;\n"
                       "    #1 $display;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2 7 8 1 2 1 2 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(LocalArraySim, ABlocksArrayInAChildInstanceIsReadAndWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c;\n"
                       "  int a [2] = '{1, 2};\n"
                       "  initial begin\n"
                       "    begin\n"
                       "      int a [2];\n"
                       "      a[1] = 6;\n"
                       "      a[0] = a[1] + 1;\n"
                       "      $write(\"%0d %0d \", a[0], a[1]);\n"
                       "    end\n"
                       "    begin\n"
                       "      int b [2];\n"
                       "      b[1] = 4;\n"
                       "      $write(\"%0d \", b[1]);\n"
                       "    end\n"
                       "    $display(\"%0d %0d\", a[0], a[1]);\n"
                       "  end\n"
                       "endmodule\n"
                       "module t;\n"
                       "  c u();\n"
                       "endmodule\n",
                       f),
            "7 6 4 1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct SubroutinePlace {
  std::string_view before;
  std::string_view after;
};

constexpr SubroutinePlace kSubroutinePlaces[] = {
    {"module t;\n", "  initial run();\nendmodule\n"},
    {"interface i;\n",
     "  initial run();\nendinterface\nmodule t;\n  i u();\nendmodule\n"},
    {"program pr;\n",
     "  initial run();\nendprogram\nmodule t;\n  pr u();\nendmodule\n"},
    {"package p;\n", "endpackage\nmodule t;\n  initial p::run();\nendmodule\n"},
    {"", "module t;\n  initial run();\nendmodule\n"},
    {"class C;\n",
     "endclass\nmodule t;\n  C c = new;\n  initial c.run();\nendmodule\n"},
    {"module t;\n  if (1) begin : g\n",
     "  initial run();\n  end\nendmodule\n"}};

TEST(LocalArraySim, ALikeNamedLocalOfAnotherSubroutineIsAnotherVariable) {
  for (const SubroutinePlace& place : kSubroutinePlaces) {
    const std::string kSource =
        std::string(place.before) +
        "  function automatic void ff();\n"
        "    int l [3];\n"
        "    l[2] = 7;\n"
        "  endfunction\n"
        "  function automatic int fa();\n"
        "    int l [int];\n"
        "    l[2] = 20;\n"
        "    l[5] = 50;\n"
        "    return l.num() * 100 + l[2];\n"
        "  endfunction\n"
        "  function automatic int fd();\n"
        "    int l [];\n"
        "    l = new[3];\n"
        "    l[2] = 4;\n"
        "    return l.size() * 100 + l[2];\n"
        "  endfunction\n"
        "  function automatic int fq();\n"
        "    int l [$];\n"
        "    repeat (3) l.push_back(1);\n"
        "    l[2] = 9;\n"
        "    return l.size() * 100 + l[2];\n"
        "  endfunction\n"
        "  task automatic ta();\n"
        "    int l [int];\n"
        "    l[2] = 30;\n"
        "    $display(\"%0d %0d\", l.num(), l[2]);\n"
        "  endtask\n"
        "  task automatic td();\n"
        "    int l [];\n"
        "    l = new[3];\n"
        "    l[2] = 5;\n"
        "    $write(\"%0d %0d \", l.size(), l[2]);\n"
        "  endtask\n"
        "  task automatic tq();\n"
        "    int l [$];\n"
        "    repeat (3) l.push_back(1);\n"
        "    l[2] = 6;\n"
        "    $write(\"%0d %0d \", l.size(), l[2]);\n"
        "  endtask\n"
        "  task automatic run();\n"
        "    ff();\n"
        "    $write(\"%0d %0d %0d \", fa(), fd(), fq());\n"
        "    td();\n"
        "    tq();\n"
        "    ta();\n"
        "  endtask\n" +
        std::string(place.after);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "220 304 309 3 5 3 6 1 30\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(LocalArraySim, ALocalStartsAfreshOrIsKeptByItsLifetimeInEachPlace) {
  for (const SubroutinePlace& place : kSubroutinePlaces) {
    const bool kInClass = place.before.starts_with("class");
    const std::string kSource = std::format(
        "{0}"
        "  function automatic int fresh();\n"
        "    int l [2];\n"
        "    logic [3:0] x [1];\n"
        "    if (x[0] !== 4'bxxxx) return 99;\n"
        "    x[0] = 1;\n"
        "    l[1] = l[1] + 1;\n"
        "    return l[1];\n"
        "  endfunction\n"
        "  task automatic tfresh();\n"
        "    int l [2];\n"
        "    l[1] = l[1] + 2;\n"
        "    $write(\"%0d \", l[1]);\n"
        "  endtask\n"
        "  function {1} int kept();\n"
        "    {2}int l [2];\n"
        "    l[1] = l[1] + 3;\n"
        "    return l[1];\n"
        "  endfunction\n"
        "  task {1} tkept();\n"
        "    {2}int l [2];\n"
        "    l[1] = l[1] + 4;\n"
        "    $write(\"%0d \", l[1]);\n"
        "  endtask\n"
        "  task automatic run();\n"
        "    repeat (2) $write(\"%0d \", fresh());\n"
        "    repeat (2) tfresh();\n"
        "    repeat (2) $write(\"%0d \", kept());\n"
        "    repeat (2) tkept();\n"
        "    $display;\n"
        "  endtask\n"
        "{3}",
        place.before, kInClass ? "automatic" : "static",
        kInClass ? "static " : "", place.after);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1 1 2 2 3 6 4 8 \n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(LocalArraySim, ANestedBlocksLocalTakesTheLifetimeOfItsTaskInEachPlace) {
  for (const SubroutinePlace& place : kSubroutinePlaces) {
    const bool kInClass = place.before.starts_with("class");
    const std::string kSource = std::format(
        "{0}"
        "  task automatic tfresh();\n"
        "    repeat (2) begin\n"
        "      int x;\n"
        "      int m [2];\n"
        "      x = x + 1;\n"
        "      m[1] = m[1] + 1;\n"
        "      $write(\"%0d%0d \", x, m[1]);\n"
        "    end\n"
        "  endtask\n"
        "  task {1} tkept();\n"
        "    repeat (2) begin\n"
        "      {2}int x;\n"
        "      {2}int m [2];\n"
        "      x = x + 1;\n"
        "      m[1] = m[1] + 1;\n"
        "      $write(\"%0d%0d \", x, m[1]);\n"
        "    end\n"
        "  endtask\n"
        "  task automatic run();\n"
        "    repeat (2) tfresh();\n"
        "    repeat (2) tkept();\n"
        "    $display;\n"
        "  endtask\n"
        "{3}",
        place.before, kInClass ? "automatic" : "static",
        kInClass ? "static " : "", place.after);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "11 11 11 11 11 22 33 44 \n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(LocalArraySim, APackagesTaskKeepsItsLifetimeBesideAModulesOfItsName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  task static tkept();\n"
                       "    int l [2];\n"
                       "    l[1] = l[1] + 1;\n"
                       "    $write(\"%0d \", l[1]);\n"
                       "  endtask\n"
                       "  task automatic tfresh();\n"
                       "    int l [2];\n"
                       "    l[1] = l[1] + 1;\n"
                       "    $write(\"%0d \", l[1]);\n"
                       "  endtask\n"
                       "endpackage\n"
                       "module t;\n"
                       "  task automatic tkept();\n"
                       "  endtask\n"
                       "  task static tfresh();\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    repeat (2) p::tkept();\n"
                       "    repeat (2) p::tfresh();\n"
                       "    $display;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2 1 1 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
