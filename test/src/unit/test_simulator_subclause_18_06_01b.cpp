#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

const char* const kPackets =
    "class Packet;\n"
    "  rand bit [7:0] kind;\n"
    "  rand bit [7:0] size;\n"
    "  constraint bounded { size < 64; }\n"
    "endclass\n"
    "class Framed extends Packet;\n"
    "  constraint even { size[0] == 0; }\n"
    "endclass\n"
    "class Oversized extends Packet;\n"
    "  constraint oversize { size > 100; }\n"
    "endclass\n";

TEST(RandomizeMethodRun, TheVirtualMethodRandomizesTheObjectsOwnClass) {
  SimFixture f;
  std::string out =
      RunCapture(std::string(kPackets) +
                     "module t;\n"
                     "  int success = 0, held = 0, evens = 0;\n"
                     "  initial begin\n"
                     "    static Framed fr = new;\n"
                     "    static Packet handle = fr;\n"
                     "    repeat (32) begin\n"
                     "      if (handle.randomize()) success++;\n"
                     "      if (fr.size < 64) held++;\n"
                     "      if (fr.size[0] == 0) evens++;\n"
                     "    end\n"
                     "    $display(\"%0d %0d %0d\", success, held, evens);\n"
                     "  end\n"
                     "endmodule\n",
                 f);
  EXPECT_EQ(out, "32 32 32\n");
}

TEST(RandomizeMethodRun, ADerivedClassCanRenderTheConstraintsUnsatisfiable) {
  SimFixture f;
  std::string out =
      RunCapture(std::string(kPackets) +
                     "module t;\n"
                     "  int success;\n"
                     "  initial begin\n"
                     "    static Oversized ov = new;\n"
                     "    ov.size = 5;\n"
                     "    success = ov.randomize();\n"
                     "    $display(\"%0d %0d\", success, ov.size);\n"
                     "  end\n"
                     "endmodule\n",
                 f);
  EXPECT_EQ(out, "0 5\n");
}

TEST(RandomizeMethodRun, AnyHandleExpressionNamesTheObjectRandomized) {
  SimFixture f;
  std::string out =
      RunCapture(std::string(kPackets) +
                     "class Holder;\n"
                     "  Packet inner;\n"
                     "  function new(); inner = new; endfunction\n"
                     "endclass\n"
                     "module t;\n"
                     "  Packet arr[2];\n"
                     "  Holder h;\n"
                     "  Packet made;\n"
                     "  function automatic Packet make();\n"
                     "    made = new;\n"
                     "    made.size = 200;\n"
                     "    return made;\n"
                     "  endfunction\n"
                     "  int r1, r2, r3;\n"
                     "  initial begin\n"
                     "    arr[1] = new;\n"
                     "    arr[1].size = 200;\n"
                     "    h = new;\n"
                     "    h.inner.size = 200;\n"
                     "    r1 = arr[1].randomize();\n"
                     "    r2 = h.inner.randomize();\n"
                     "    r3 = make().randomize();\n"
                     "    $display(\"%0d %0d %0d %0d %0d %0d\", r1, r2, r3,\n"
                     "             arr[1].size < 64, h.inner.size < 64,\n"
                     "             made.size < 64);\n"
                     "  end\n"
                     "endmodule\n",
                 f);
  EXPECT_EQ(out, "1 1 1 1 1 1\n");
}

TEST(RandomizeMethodRun, AnyHandleExpressionTakesAnInlineConstraint) {
  SimFixture f;
  std::string out =
      RunCapture(std::string(kPackets) +
                     "class Holder;\n"
                     "  Packet inner;\n"
                     "  function new(); inner = new; endfunction\n"
                     "endclass\n"
                     "module t;\n"
                     "  Packet arr[1];\n"
                     "  Holder h;\n"
                     "  int r1, r2;\n"
                     "  initial begin\n"
                     "    arr[0] = new;\n"
                     "    h = new;\n"
                     "    r1 = arr[0].randomize() with { size == 7; };\n"
                     "    r2 = h.inner.randomize() with { size == 9; };\n"
                     "    $display(\"%0d %0d %0d %0d\", r1, r2, arr[0].size,\n"
                     "             h.inner.size);\n"
                     "  end\n"
                     "endmodule\n",
                 f);
  EXPECT_EQ(out, "1 1 7 9\n");
}

TEST(RandomizeMethodRun, ANullHandleExpressionIsReported) {
  SimFixture f;
  auto* design = ElaborateSrc(std::string(kPackets) +
                                  "module t;\n"
                                  "  Packet arr[1];\n"
                                  "  int r = 5;\n"
                                  "  initial r = arr[0].randomize();\n"
                                  "endmodule\n",
                              f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "method 'randomize' called through a null handle",
                            15, "8.4"));
}

TEST(RandomizeMethodRun, ACallWrittenWithoutItsListRandomizes) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C;\n"
      "    rand bit [3:0] x;\n"
      "    constraint c { x == 4'd9; }\n"
      "    function int again(); return randomize; endfunction\n"
      "  endclass\n"
      "  typedef struct { int randomize; } s_t;\n"
      "  C h = new;\n"
      "  s_t s;\n"
      "  s_t sa [2];\n"
      "  int ok1, ok2, field, element;\n"
      "  initial begin\n"
      "    s.randomize = 6;\n"
      "    sa[1].randomize = 4;\n"
      "    ok1 = h.randomize;\n"
      "    h.x = 0;\n"
      "    ok2 = h.again();\n"
      "    field = s.randomize;\n"
      "    element = sa[1].randomize;\n"
      "    $display(\"%0d %0d %0d %0d %0d\", ok1, ok2, h.x, field, element);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1 9 6 4\n");
}

TEST(RandomizeMethodRun, AClassWithoutRandomVariablesSucceedsUntouched) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Plain;\n"
                       "  int a = 5;\n"
                       "  bit [7:0] b = 8'h3c;\n"
                       "endclass\n"
                       "module t;\n"
                       "  initial begin\n"
                       "    static Plain p = new;\n"
                       "    int ok;\n"
                       "    ok = p.randomize();\n"
                       "    $display(\"%0d %0d %0d\", ok, p.a, p.b);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 5 60\n");
}

TEST(RandomizeMethodRun, ACallWrittenAsAStatementRandomizes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Item;\n"
                       "  rand bit [7:0] v;\n"
                       "  constraint c { v inside {[100:110]}; }\n"
                       "endclass\n"
                       "module t;\n"
                       "  initial begin\n"
                       "    static Item it = new;\n"
                       "    it.randomize();\n"
                       "    $display(\"%0d\", it.v >= 100 && it.v <= 110);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n");
}

TEST(RandomizeMethodRun, AMethodRandomizesTheObjectItsPropertyHolds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  rand bit [3:0] v;\n"
          "  constraint k { v >= 9; }\n"
          "endclass\n"
          "class B;\n"
          "  C c = new;\n"
          "endclass\n"
          "class D extends B;\n"
          "  static C sc = new;\n"
          "  C mine = new;\n"
          "  function int inherited(); return c.randomize(); endfunction\n"
          "  function int block();\n"
          "    return mine.randomize() with { v < 10; };\n"
          "  endfunction\n"
          "  function int listed();\n"
          "    return mine.randomize(v) with { v > 14; };\n"
          "  endfunction\n"
          "  function void statement(); void'(mine.randomize()); endfunction\n"
          "  static function int shared(); return sc.randomize(); endfunction\n"
          "  task timed(output int ok); #1 ok = mine.randomize(); endtask\n"
          "endclass\n"
          "module t;\n"
          "  C c = new, mine = new, sc = new;\n"
          "  D d = new;\n"
          "  int ok;\n"
          "  initial begin\n"
          "    ok = d.inherited();\n"
          "    $display(\"%0d %0d\", ok, d.c.v >= 9);\n"
          "    ok = d.block();\n"
          "    $display(\"%0d %0d\", ok, d.mine.v);\n"
          "    ok = d.listed();\n"
          "    $display(\"%0d %0d\", ok, d.mine.v);\n"
          "    d.mine.v = 0;\n"
          "    d.statement();\n"
          "    $display(\"%0d\", d.mine.v >= 9);\n"
          "    d.mine.v = 0;\n"
          "    d.timed(ok);\n"
          "    $display(\"%0d %0d\", ok, d.mine.v >= 9);\n"
          "    ok = D::shared();\n"
          "    $display(\"%0d %0d\", ok, D::sc.v >= 9);\n"
          "    $display(\"%0d %0d %0d\", c.v, mine.v, sc.v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1\n"
      "1 9\n"
      "1 15\n"
      "1\n"
      "1 1\n"
      "1 1\n"
      "0 0 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RandomizeMethodRun, ANullPropertyIsReportedOnce) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  rand bit [3:0] x;\n"
      "endclass\n"
      "class D;\n"
      "  C c;\n"
      "  function int go(); return c.randomize(); endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C c = new;\n"
      "  D d = new;\n"
      "  initial $display(\"%0d %0d\", d.go(), c.x);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "method 'randomize' called through the null handle 'c'", 6, "8.4"));
}

TEST(RandomizeMethodRun, SuperAndABaseScopeRandomizeTheWholeRunningObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B;\n"
          "  rand bit [3:0] x;\n"
          "  constraint c { x == 5; }\n"
          "endclass\n"
          "class D extends B;\n"
          "  rand bit [3:0] y;\n"
          "  constraint d { y == x + 2; }\n"
          "  function int through_super(); return super.randomize(); "
          "endfunction\n"
          "  function int through_scope(); return B::randomize(); endfunction\n"
          "  function int through_own_scope(); return D::randomize(); "
          "endfunction\n"
          "  function int with_block();\n"
          "    return super.randomize() with { x > 4; x < 6; };\n"
          "  endfunction\n"
          "  function int with_contradiction();\n"
          "    return super.randomize() with { x == 6; };\n"
          "  endfunction\n"
          "  function void clear(); x = 0; y = 0; endfunction\n"
          "endclass\n"
          "module t;\n"
          "  B other = new;\n"
          "  D d = new;\n"
          "  int r;\n"
          "  initial begin\n"
          "    r = d.through_super();\n"
          "    $display(\"%0d %0d %0d\", r, d.x, d.y);\n"
          "    d.clear();\n"
          "    r = d.through_scope();\n"
          "    $display(\"%0d %0d %0d\", r, d.x, d.y);\n"
          "    d.clear();\n"
          "    r = d.through_own_scope();\n"
          "    $display(\"%0d %0d %0d\", r, d.x, d.y);\n"
          "    d.clear();\n"
          "    r = d.with_block();\n"
          "    $display(\"%0d %0d %0d\", r, d.x, d.y);\n"
          "    r = d.with_contradiction();\n"
          "    $display(\"%0d %0d\", r, other.x);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 5 7\n1 5 7\n1 5 7\n1 5 7\n0 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RandomizeMethodRun,
     ASpecializedOrPackagedBaseScopeRandomizesTheRunningObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  class B;\n"
                 "    rand bit [3:0] x;\n"
                 "    constraint c { x == 5; }\n"
                 "  endclass\n"
                 "endpackage\n"
                 "class G #(int N = 1);\n"
                 "  rand bit [3:0] x;\n"
                 "  constraint c { x == N; }\n"
                 "endclass\n"
                 "class D extends p::B;\n"
                 "  function int go(); return p::B::randomize(); endfunction\n"
                 "endclass\n"
                 "class E extends G #(9);\n"
                 "  function int go(); return G#(9)::randomize(); endfunction\n"
                 "endclass\n"
                 "class Apart;\n"
                 "  bit [3:0] x = 3;\n"
                 "  function int go();\n"
                 "    bit [3:0] v;\n"
                 "    int ok;\n"
                 "    ok = std::randomize(v) with { v == 12; };\n"
                 "    return ok * 100 + v;\n"
                 "  endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  D d = new;\n"
                 "  E e = new;\n"
                 "  Apart a = new;\n"
                 "  int r;\n"
                 "  initial begin\n"
                 "    r = d.go();\n"
                 "    $display(\"%0d %0d\", r, d.x);\n"
                 "    r = e.go();\n"
                 "    $display(\"%0d %0d\", r, e.x);\n"
                 "    r = a.go();\n"
                 "    $display(\"%0d %0d\", r, a.x);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 5\n1 9\n112 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RandomizeMethodRun, AnObjectOfABuiltInClassLeavesEveryOtherObjectAlone) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C; rand bit [31:0] v; endclass\n"
                 "class H;\n"
                 "  process p;\n"
                 "  function int go(); return p.randomize(); endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  C c = new;\n"
                 "  H h = new;\n"
                 "  process p, held [2];\n"
                 "  mailbox m = new;\n"
                 "  semaphore s = new(1);\n"
                 "  weak_reference #(C) w;\n"
                 "  function automatic process me();\n"
                 "    return process::self();\n"
                 "  endfunction\n"
                 "  initial begin\n"
                 "    p = process::self();\n"
                 "    held[1] = p;\n"
                 "    h.p = p;\n"
                 "    w = new(c);\n"
                 "    c.v = 7;\n"
                 "    $display(\"%0d %0d %0d\", p.randomize(), "
                 "h.p.randomize(), h.go());\n"
                 "    $display(\"%0d %0d\", held[1].randomize(), "
                 "me().randomize());\n"
                 "    $display(\"%0d %0d %0d\", m.randomize(), "
                 "s.randomize(), w.randomize());\n"
                 "    $display(\"%0d\", c.v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1 1\n1 1\n1 1 1\n7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RandomizeMethodRun, AnInlineConstraintDecidesABuiltInObjectsResult) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int lim = 3;\n"
                 "  process p;\n"
                 "  mailbox m = new;\n"
                 "  int holds, fails, own, box;\n"
                 "  initial begin\n"
                 "    p = process::self();\n"
                 "    holds = p.randomize() with { lim == 3; };\n"
                 "    fails = p.randomize() with { lim == 3; lim > 3; };\n"
                 "    own = process::self().randomize() with "
                 "{ local::lim == 3; };\n"
                 "    box = m.randomize() with { lim > 3; };\n"
                 "    $display(\"%0d %0d %0d %0d\", holds, fails, own, box);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 0 1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RandomizeMethodRun, SeedingAProcessLeavesAnObjectsGeneratorAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; rand bit [31:0] v; endclass\n"
                       "module t;\n"
                       "  C c = new;\n"
                       "  process p;\n"
                       "  bit [31:0] first;\n"
                       "  initial begin\n"
                       "    p = process::self();\n"
                       "    c.srandom(11);\n"
                       "    void'(c.randomize());\n"
                       "    first = c.v;\n"
                       "    c.srandom(11);\n"
                       "    p.srandom(5);\n"
                       "    void'(c.randomize());\n"
                       "    $display(\"%0d\", c.v == first);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
