#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_named_reads.h"

using namespace delta;

namespace {

TEST(AlwaysCombScopedCallSim, DeeperInstanceFunctionReadWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  int g;\n"
                       "  function int f(int x); return x + g; endfunction\n"
                       "endmodule\n"
                       "module mid;\n"
                       "  leaf t();\n"
                       "endmodule\n"
                       "module top;\n"
                       "  mid s();\n"
                       "  int a, y;\n"
                       "  always_comb y = s.t.f(a);\n"
                       "  initial begin\n"
                       "    #1 s.t.g = 5;\n"
                       "    #1 $display(\"y=%0d\", y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "y=5\n");
}

TEST(AlwaysCombScopedCallSim, TopRootedPathFunctionReadWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  int g;\n"
                       "  function int f(int x); return x + g; endfunction\n"
                       "endmodule\n"
                       "module top;\n"
                       "  sub s();\n"
                       "  int a, y;\n"
                       "  always_comb y = top.s.f(a);\n"
                       "  initial begin\n"
                       "    #1 s.g = 5;\n"
                       "    #1 $display(\"y=%0d\", y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "y=5\n");
}

TEST(AlwaysCombScopedCallSim, ClassStaticMethodModuleReadWakes) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int ext;\n"
          "  class C;\n"
          "    static function int f(int x); return x + ext; endfunction\n"
          "  endclass\n"
          "  int a, y;\n"
          "  always_comb y = C::f(a);\n"
          "  initial begin\n"
          "    #1 ext = 5;\n"
          "    #1 $display(\"y=%0d\", y);\n"
          "  end\n"
          "endmodule\n",
          f),
      "y=5\n");
}

TEST(AlwaysCombScopedCallSim, PackageClassStaticMethodReadWakes) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  class C;\n"
                 "    static int g;\n"
                 "    static function int f(int x); return x + g; endfunction\n"
                 "  endclass\n"
                 "endpackage\n"
                 "module t;\n"
                 "  int a, y;\n"
                 "  always_comb y = p::C::f(a);\n"
                 "  initial begin\n"
                 "    #1 p::C::g = 5;\n"
                 "    #1 $display(\"y=%0d\", y);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "y=5\n");
}

TEST(AlwaysCombMethodObjectSim, AChangeOfAnObjectRunsItsMethodsAgain) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  string ps = \"a\";\n"
                 "endpackage\n"
                 "module t;\n"
                 "  typedef enum {A, B, C} e;\n"
                 "  e v = A, x, l;\n"
                 "  string s = \"ab\";\n"
                 "  int q[$];\n"
                 "  int n, f, w, g;\n"
                 "  function int len(); return s.len(); endfunction\n"
                 "  always_comb x = v.next();\n"
                 "  always_latch if (n > 0) l = v.prev();\n"
                 "  always_comb n = q.size() + 1;\n"
                 "  always_comb f = len();\n"
                 "  always_comb w = p::ps.len();\n"
                 "  initial begin\n"
                 "    #1 $display(\"%s %s %0d %0d %0d\", x.name(), l.name(), "
                 "n, f, w);\n"
                 "    v = B; s = \"abc\"; q.push_back(4); p::ps = \"abcd\";\n"
                 "    #1 $display(\"%s %s %0d %0d %0d\", x.name(), l.name(), "
                 "n, f, w);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "B C 1 2 1\nC A 2 3 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombMethodObjectSim, AChangeOfASlicesRightBoundRunsItAgain) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int q[$] = '{1, 2, 3};\n"
                       "  int r[$];\n"
                       "  int hi = 0;\n"
                       "  always_comb r = q[0:hi];\n"
                       "  initial begin\n"
                       "    #1 $display(\"%0d\", r.size());\n"
                       "    hi = 2;\n"
                       "    #1 $display(\"%0d\", r.size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombMethodObjectSim,
     AClassObjectIsLeftOutAndItsMethodsArgumentIsNot) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class K;\n"
          "    int held;\n"
          "    function new(int v); held = v; endfunction\n"
          "    function int next(int step); return held + step; endfunction\n"
          "  endclass\n"
          "  K h = new(10);\n"
          "  int a = 0, y;\n"
          "  always_comb y = h.next(a);\n"
          "  initial begin\n"
          "    #1 h = new(20);\n"
          "    #1 $display(\"%0d\", y);\n"
          "    a = 1;\n"
          "    #1 $display(\"%0d\", y);\n"
          "  end\n"
          "endmodule\n",
          f),
      "10\n21\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombNamedReadSim, OnlyTheNamedObjectWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const NamedRead& named : kNamedReads) {
      ExpectRunsAt(procedure, named, "0\n2\n");
    }
  }
}

TEST(AlwaysCombNamedReadSim, ASelectedInstancesSignalReadByAFunctionWakes) {
  for (const char* index : {"1", "P", "P - 0"}) {
    const std::string kDeclarations =
        "localparam int P = 1; leaf u[2](); logic v = 0;"
        " function logic inner(); return u[" +
        std::string(index) +
        "].v; endfunction function logic f(); return inner(); endfunction";
    ExpectRunsAt("always_comb",
                 {.declarations = kDeclarations.c_str(),
                  .read = "f()",
                  .unrelated = "v = 1; u[0].v = 1",
                  .related = "u[1].v = 1"},
                 "0\n2\n");
  }
}

TEST(AlwaysCombNamedReadSim, AVariableNamedLikeAPropertyDoesNotWake) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class K;\n"
                       "    int held = 3;\n"
                       "  endclass\n"
                       "  K h = new;\n"
                       "  int held = 0;\n"
                       "  int y;\n"
                       "  always_comb begin\n"
                       "    y = h.held;\n"
                       "    $display(\"%0d at %0t\", y, $time);\n"
                       "  end\n"
                       "  initial #1 held = 1;\n"
                       "endmodule\n",
                       f),
            "3 at 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombNamedReadSim, AClockvarWakesOnlyWhenItsSampleChanges) {
  for (const char* procedure : {"always_comb", "always @*"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture("module t;\n"
                         "  bit clk = 0;\n"
                         "  logic a = 0, y;\n"
                         "  clocking cb @(posedge clk);\n"
                         "    input a;\n"
                         "  endclocking\n"
                         "  " +
                             std::string(procedure) +
                             " begin\n"
                             "    y = cb.a;\n"
                             "    if ($time > 10) $display(\"%0t\", $time);\n"
                             "  end\n"
                             "  always #5 clk = ~clk;\n"
                             "  initial begin\n"
                             "    #12 a = 1;\n"
                             "    #30 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "15\n")
        << procedure;
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(AlwaysCombNamedReadSim, AStaticArraysElementWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture("module t;\n"
                         "  class C;\n"
                         "    static int a[2];\n"
                         "  endclass\n"
                         "  int y;\n"
                         "  " +
                             std::string(procedure) +
                             " y = C::a[1] + 1;\n"
                             "  initial begin\n"
                             "    #1 C::a[1] = 4;\n"
                             "    #1 $display(\"%0d\", y);\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "5\n")
        << procedure;
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

}  // namespace
