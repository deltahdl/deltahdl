#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(LifetimeSim, CompilationUnitVariableIsOneStaticSharedByModules) {
  SimFixture f;
  EXPECT_EQ(RunCapture("int g;\n"
                       "module a;\n"
                       "  initial g = 5;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  a u();\n"
                       "  initial #1 $display(\"%0d\", g);\n"
                       "endmodule\n",
                       f),
            "5\n");
}

TEST(LifetimeSim, InterfaceAndProgramVariablesOutliveTheProcessWritingThem) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc;\n"
                       "  int v;\n"
                       "  initial v = 3;\n"
                       "  initial #1 $display(\"i %0d\", v);\n"
                       "endinterface\n"
                       "program prg;\n"
                       "  int v;\n"
                       "  initial v = 4;\n"
                       "  initial #2 $display(\"p %0d\", v);\n"
                       "endprogram\n"
                       "module top;\n"
                       "  ifc i();\n"
                       "  prg p();\n"
                       "endmodule\n",
                       f),
            "i 3\np 4\n");
}

TEST(LifetimeSim, TaskLocalsTakeTheTasksLifetimeUnlessStatedOtherwise) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  task st(output int r, output int a);\n"
                       "    int c;\n"
                       "    automatic int x = 0;\n"
                       "    c++;\n"
                       "    x++;\n"
                       "    r = c;\n"
                       "    a = x;\n"
                       "  endtask\n"
                       "  task automatic at(output int r, output int a);\n"
                       "    int c;\n"
                       "    static int s;\n"
                       "    c++;\n"
                       "    s++;\n"
                       "    r = c;\n"
                       "    a = s;\n"
                       "  endtask\n"
                       "  int r, a;\n"
                       "  initial begin\n"
                       "    st(r, a);\n"
                       "    st(r, a);\n"
                       "    $display(\"st %0d %0d\", r, a);\n"
                       "    at(r, a);\n"
                       "    at(r, a);\n"
                       "    $display(\"at %0d %0d\", r, a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "st 2 1\nat 1 2\n");
}

TEST(LifetimeSim, ForkSpawnedByAnAutomaticTaskKeepsItsLocalsAlive) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  task automatic t(int v);\n"
                       "    int x;\n"
                       "    x = v;\n"
                       "    fork\n"
                       "      #2 $display(\"x %0d\", x);\n"
                       "    join_none\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    t(5);\n"
                       "    t(7);\n"
                       "    $display(\"returned\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "returned\nx 5\nx 7\n");
}

TEST(LifetimeSim, HierarchicalReferenceAboveTheDeclarationReachesIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  initial top.v = 1;\n"
                       "  int v;\n"
                       "  initial #1 $display(\"%0d\", v);\n"
                       "endmodule\n",
                       f),
            "1\n");
}

struct AutomaticScope {
  std::string_view name;
  std::string_view before_block;
  std::string_view after_block;
};

constexpr AutomaticScope kAutomaticScopes[] = {
    {"module", "module automatic top;\n", "endmodule\n"},
    {"generate block", "module automatic top;\n  if (1) begin : g\n",
     "  end\nendmodule\n"},
    {"interface", "interface automatic ifc;\n",
     "endinterface\nmodule top;\n  ifc i();\nendmodule\n"},
    {"program", "program automatic prg;\n",
     "endprogram\nmodule top;\n  prg p();\nendmodule\n"},
};

TEST(LifetimeSim, DISABLED_AutomaticScopesBlockLocalIsInitializedOnEachEntry) {
  for (const auto& scope : kAutomaticScopes) {
    SCOPED_TRACE(scope.name);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string(scope.before_block) +
                             "  initial begin\n"
                             "    for (int k = 0; k < 3; k++) begin\n"
                             "      int n = 0;\n"
                             "      n++;\n"
                             "      $write(\"%0d\", n);\n"
                             "    end\n"
                             "    $display;\n"
                             "  end\n" +
                             std::string(scope.after_block),
                         f),
              "111\n");
  }
}

TEST(LifetimeSim, AutomaticModuleKeepsItsOwnVariablesAndStaticTasksStatic) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module automatic top;\n"
                       "  int i;\n"
                       "  task bump;\n"
                       "    i++;\n"
                       "  endtask\n"
                       "  task static sc(output int r);\n"
                       "    int c;\n"
                       "    c++;\n"
                       "    r = c;\n"
                       "  endtask\n"
                       "  task ac(output int r);\n"
                       "    static int c;\n"
                       "    c++;\n"
                       "    r = c;\n"
                       "  endtask\n"
                       "  int r, s;\n"
                       "  initial begin\n"
                       "    bump();\n"
                       "    bump();\n"
                       "    sc(r);\n"
                       "    sc(r);\n"
                       "    ac(s);\n"
                       "    ac(s);\n"
                       "    $display(\"%0d %0d %0d\", i, r, s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 2 2\n");
}

TEST(LifetimeSim, AutomaticPackageInterfaceAndProgramSubroutinesStartAfresh) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package automatic p;\n"
                       "  function int f;\n"
                       "    int c;\n"
                       "    c++;\n"
                       "    return c;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "interface automatic ifc;\n"
                       "  function int g;\n"
                       "    int c;\n"
                       "    c++;\n"
                       "    return c;\n"
                       "  endfunction\n"
                       "endinterface\n"
                       "program automatic prg;\n"
                       "  function int h;\n"
                       "    int c;\n"
                       "    c++;\n"
                       "    return c;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    void'(h());\n"
                       "    #1 $display(\"p %0d\", h());\n"
                       "  end\n"
                       "endprogram\n"
                       "module top;\n"
                       "  ifc i();\n"
                       "  prg q();\n"
                       "  initial begin\n"
                       "    void'(p::f());\n"
                       "    void'(i.g());\n"
                       "    $display(\"%0d %0d\", p::f(), i.g());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1\np 1\n");
}

TEST(LifetimeSim, ClassMethodLocalStartsAfreshOnEachCall) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  function int f;\n"
                       "    int c;\n"
                       "    c++;\n"
                       "    return c;\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module top;\n"
                       "  C h = new;\n"
                       "  initial begin\n"
                       "    void'(h.f());\n"
                       "    $display(\"%0d\", h.f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n");
}

TEST(LifetimeSim, NonblockingWriteOfANonStaticPropertyLands) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  int v;\n"
                       "endclass\n"
                       "module top;\n"
                       "  C h = new;\n"
                       "  initial begin\n"
                       "    h.v <= 6;\n"
                       "    $display(\"%0d\", h.v);\n"
                       "    #1 $display(\"%0d\", h.v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n6\n");
}

TEST(LifetimeSim, StaticSubroutineLocalsAreReachedByPath) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  task t;\n"
                       "    int x;\n"
                       "    x++;\n"
                       "  endtask\n"
                       "endmodule\n"
                       "module top;\n"
                       "  task t;\n"
                       "    int x;\n"
                       "    x = x + 1;\n"
                       "  endtask\n"
                       "  task automatic ta;\n"
                       "    static int s;\n"
                       "    int a;\n"
                       "    s++;\n"
                       "  endtask\n"
                       "  function int f;\n"
                       "    int v;\n"
                       "    v = 9;\n"
                       "    return v;\n"
                       "  endfunction\n"
                       "  task tb;\n"
                       "    begin : blk\n"
                       "      static int y;\n"
                       "      y = 4;\n"
                       "    end\n"
                       "  endtask\n"
                       "  sub u();\n"
                       "  initial begin\n"
                       "    t();\n"
                       "    t();\n"
                       "    ta();\n"
                       "    ta();\n"
                       "    void'(f());\n"
                       "    tb();\n"
                       "    u.t();\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", t.x, ta.s, f.v, "
                       "tb.blk.y, top.u.t.x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 2 9 4 1\n");
}

std::string TaskLocalWrittenThroughAPath(std::string_view calls_before) {
  return std::string(
             "module top;\n"
             "  task t(output int r);\n"
             "    int x;\n"
             "    x = x + 1;\n"
             "    r = x;\n"
             "  endtask\n"
             "  int r;\n"
             "  initial begin\n") +
         std::string(calls_before) +
         "    t.x = 5;\n"
         "    t(r);\n"
         "    $display(\"%0d\", r);\n"
         "  end\n"
         "endmodule\n";
}

TEST(LifetimeSim, WriteThroughAPathAfterACallIsSeenByTheNextCall) {
  SimFixture f;
  EXPECT_EQ(RunCapture(TaskLocalWrittenThroughAPath("    t(r);\n"), f), "6\n");
}

TEST(LifetimeSim, DISABLED_WriteThroughAPathBeforeTheFirstCallIsKept) {
  SimFixture f;
  EXPECT_EQ(RunCapture(TaskLocalWrittenThroughAPath(""), f), "6\n");
}

TEST(LifetimeSim, NamedBlocksStaticIsReachedBesideAnUnnamedBlocksTwin) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  initial begin\n"
                       "    begin\n"
                       "      static int x = 1;\n"
                       "    end\n"
                       "    begin : nb\n"
                       "      static int x = 2;\n"
                       "    end\n"
                       "  end\n"
                       "  initial #1 $display(\"%0d\", nb.x);\n"
                       "endmodule\n",
                       f),
            "2\n");
}

TEST(LifetimeSim, ASubroutinesNamedBlockStaticIsNotItsBodysTwin) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  task tk;\n"
                       "    static int x = 1;\n"
                       "    begin : b\n"
                       "      static int x = 2;\n"
                       "      $display(\"%0d\", x);\n"
                       "    end\n"
                       "    $display(\"%0d\", x);\n"
                       "  endtask\n"
                       "  function int fn();\n"
                       "    static int y = 3;\n"
                       "    begin : c\n"
                       "      static int y = 4;\n"
                       "      fn = y * 10;\n"
                       "    end\n"
                       "    fn = fn + y;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    tk();\n"
                       "    $display(\"%0d\", fn());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2\n1\n43\n");
}

TEST(LifetimeSim, AStaticOfEachLabeledStatementOfATaskIsNotItsBodysTwin) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int g = 1;\n"
                       "  int a[1];\n"
                       "  task tk;\n"
                       "    static int x = g;\n"
                       "    fork : fk\n"
                       "      static int x = g + 1;\n"
                       "      $display(\"%0d\", x);\n"
                       "    join\n"
                       "    l1: if (1) begin\n"
                       "      static int x = g + 2;\n"
                       "      $display(\"%0d\", x);\n"
                       "    end\n"
                       "    l2: case (1)\n"
                       "      1: begin\n"
                       "        static int x = g + 3;\n"
                       "        $display(\"%0d\", x);\n"
                       "      end\n"
                       "    endcase\n"
                       "    l3: repeat (1) begin\n"
                       "      static int x = g + 4;\n"
                       "      $display(\"%0d\", x);\n"
                       "    end\n"
                       "    l4: for (int i = 0; i < 1; i++) begin\n"
                       "      static int x = g + 5;\n"
                       "      $display(\"%0d\", x);\n"
                       "    end\n"
                       "    l5: foreach (a[i]) begin\n"
                       "      static int x = g + 6;\n"
                       "      $display(\"%0d\", x);\n"
                       "    end\n"
                       "    l6: wait (1) begin\n"
                       "      static int x = g + 7;\n"
                       "      $display(\"%0d\", x);\n"
                       "    end\n"
                       "    $display(\"%0d\", x);\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    g = 100;\n"
                       "    tk();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2\n3\n4\n5\n6\n7\n8\n1\n");
}

TEST(LifetimeSim, AStaticOfEachLabeledStatementOfAFunctionIsNotItsBodysTwin) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int g = 1;\n"
                       "  int a[1];\n"
                       "  function int fn();\n"
                       "    static int x = g;\n"
                       "    int r;\n"
                       "    r = 0;\n"
                       "    l1: if (1) begin\n"
                       "      static int x = g + 1;\n"
                       "      r = r * 10 + x;\n"
                       "    end\n"
                       "    l2: case (1)\n"
                       "      1: begin\n"
                       "        static int x = g + 2;\n"
                       "        r = r * 10 + x;\n"
                       "      end\n"
                       "    endcase\n"
                       "    l3: repeat (1) begin\n"
                       "      static int x = g + 3;\n"
                       "      r = r * 10 + x;\n"
                       "    end\n"
                       "    l4: for (int i = 0; i < 1; i++) begin\n"
                       "      static int x = g + 4;\n"
                       "      r = r * 10 + x;\n"
                       "    end\n"
                       "    l5: foreach (a[i]) begin\n"
                       "      static int x = g + 5;\n"
                       "      r = r * 10 + x;\n"
                       "    end\n"
                       "    l6: do begin\n"
                       "      static int x = g + 6;\n"
                       "      r = r * 10 + x;\n"
                       "    end while (0);\n"
                       "    return r * 10 + x;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    g = 100;\n"
                       "    $display(\"%0d\", fn());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2345671\n");
}

TEST(LifetimeSim, ANamedBlockStaticInEachPlaceIsNotItsSubroutineBodysTwin) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  function int f();\n"
                       "    static int x = 1;\n"
                       "    begin : b\n"
                       "      static int x = 2;\n"
                       "      f = x * 10;\n"
                       "    end\n"
                       "    f = f + x;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "function int cf();\n"
                       "  static int x = 3;\n"
                       "  begin : b\n"
                       "    static int x = 4;\n"
                       "    cf = x * 10;\n"
                       "  end\n"
                       "  cf = cf + x;\n"
                       "endfunction\n"
                       "interface ifc;\n"
                       "  function int f();\n"
                       "    static int x = 5;\n"
                       "    begin : b\n"
                       "      static int x = 6;\n"
                       "      f = x * 10;\n"
                       "    end\n"
                       "    f = f + x;\n"
                       "  endfunction\n"
                       "endinterface\n"
                       "program p;\n"
                       "  function int f();\n"
                       "    static int x = 7;\n"
                       "    begin : b\n"
                       "      static int x = 8;\n"
                       "      f = x * 10;\n"
                       "    end\n"
                       "    f = f + x;\n"
                       "  endfunction\n"
                       "  initial #1 $display(\"%0d\", f());\n"
                       "endprogram\n"
                       "class C;\n"
                       "  static function int f();\n"
                       "    static int x = 1;\n"
                       "    begin : b\n"
                       "      static int x = 9;\n"
                       "      f = x * 10;\n"
                       "    end\n"
                       "    f = f + x;\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  ifc i();\n"
                       "  p q();\n"
                       "  if (1) begin : g\n"
                       "    function int f();\n"
                       "      static int x = 2;\n"
                       "      begin : b\n"
                       "        static int x = 3;\n"
                       "        f = x * 10;\n"
                       "      end\n"
                       "      f = f + x;\n"
                       "    endfunction\n"
                       "  end\n"
                       "  initial begin\n"
                       "    $display(\"%0d\", pk::f());\n"
                       "    $display(\"%0d\", cf());\n"
                       "    $display(\"%0d\", i.f());\n"
                       "    $display(\"%0d\", g.f());\n"
                       "    $display(\"%0d\", C::f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "21\n43\n65\n32\n91\n87\n");
}

TEST(LifetimeSim, ASubroutinesNamedBlockImplicitStaticIsNotItsBodysTwin) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  task tk;\n"
                       "    int x;\n"
                       "    x = 1;\n"
                       "    begin : b\n"
                       "      int x;\n"
                       "      x = 2;\n"
                       "      $display(\"%0d\", x);\n"
                       "    end\n"
                       "    $display(\"%0d\", x);\n"
                       "  endtask\n"
                       "  function int fn();\n"
                       "    int y;\n"
                       "    y = 3;\n"
                       "    begin : c\n"
                       "      int y;\n"
                       "      y = 4;\n"
                       "      fn = y * 10;\n"
                       "    end\n"
                       "    fn = fn + y;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    tk();\n"
                       "    $display(\"%0d\", fn());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2\n1\n43\n");
}

TEST(LifetimeSim, AStaticOfEachUnnamedBlockOfASubroutineIsItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int g = 1;\n"
                       "  task tk;\n"
                       "    begin\n"
                       "      static int x = g;\n"
                       "      $display(\"%0d\", x);\n"
                       "    end\n"
                       "    begin\n"
                       "      static int x = g + 1;\n"
                       "      $display(\"%0d\", x);\n"
                       "    end\n"
                       "  endtask\n"
                       "  function int fn();\n"
                       "    int r;\n"
                       "    r = 0;\n"
                       "    begin\n"
                       "      static int x = g + 2;\n"
                       "      r = r * 10 + x;\n"
                       "    end\n"
                       "    begin\n"
                       "      static int x = g + 3;\n"
                       "      r = r * 10 + x;\n"
                       "    end\n"
                       "    return r;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    g = 100;\n"
                       "    tk();\n"
                       "    $display(\"%0d\", fn());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n2\n34\n");
}

}  // namespace
