#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_simulator.h"
#include "helpers_named_reads.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

uint64_t RunAndReadVar(SimFixture& f, const std::string& src,
                       const char* var_name) {
  auto* design = ElaborateSrc(src, f);
  EXPECT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  if (!design) return ~0ull;
  LowerAndRun(design, f);
  auto* v = f.ctx.FindVariable(var_name);
  EXPECT_NE(v, nullptr);
  return v ? v->value.ToUint64() : ~0ull;
}

TEST(ImplicitSensitivitySim, WakesOnRhsOperandChange) {
  SimFixture f;
  uint64_t y = RunAndReadVar(f,
                             "module t;\n"
                             "  logic [7:0] a, b, y;\n"
                             "  always @* y = a + b;\n"
                             "  initial begin\n"
                             "    a = 8'h01; b = 8'h02;\n"
                             "    #5 a = 8'h10;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "y");
  EXPECT_EQ(y, 0x12u);
}

TEST(ImplicitSensitivitySim, WakesOnSecondRhsOperandChange) {
  SimFixture f;
  uint64_t y = RunAndReadVar(f,
                             "module t;\n"
                             "  logic [7:0] a, b, y;\n"
                             "  always @* y = a + b;\n"
                             "  initial begin\n"
                             "    a = 8'h20; b = 8'h01;\n"
                             "    #5 b = 8'h05;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "y");
  EXPECT_EQ(y, 0x25u);
}

TEST(ImplicitSensitivitySim, WakesOnSubroutineArgChange) {
  SimFixture f;
  uint64_t y =
      RunAndReadVar(f,
                    "module t;\n"
                    "  function logic [7:0] dbl(input logic [7:0] v);\n"
                    "    return v << 1;\n"
                    "  endfunction\n"
                    "  logic [7:0] a, y;\n"
                    "  always @* y = dbl(a);\n"
                    "  initial begin\n"
                    "    a = 8'h03;\n"
                    "    #5 a = 8'h05;\n"
                    "    #5 $finish;\n"
                    "  end\n"
                    "endmodule\n",
                    "y");
  EXPECT_EQ(y, 0x0Au);
}

TEST(ImplicitSensitivitySim, WakesOnCaseSelectorChange) {
  SimFixture f;
  uint64_t y = RunAndReadVar(f,
                             "module t;\n"
                             "  logic [1:0] sel;\n"
                             "  logic [7:0] y;\n"
                             "  always @*\n"
                             "    case (sel)\n"
                             "      2'b00: y = 8'h10;\n"
                             "      2'b01: y = 8'h20;\n"
                             "      default: y = 8'hFF;\n"
                             "    endcase\n"
                             "  initial begin\n"
                             "    sel = 2'b00;\n"
                             "    #5 sel = 2'b01;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "y");
  EXPECT_EQ(y, 0x20u);
}

TEST(ImplicitSensitivitySim, EachBranchAndEachCaseItemRunsUnderStar) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [1:0] sel;\n"
                       "  logic [7:0] y, z;\n"
                       "  always @* if (sel[0]) y = 8'hAA; else y = 8'hBB;\n"
                       "  always @*\n"
                       "    case (sel)\n"
                       "      2'b00: z = 8'h10;\n"
                       "      2'b01: z = 8'h20;\n"
                       "      2'b10: z = 8'h30;\n"
                       "      default: z = 8'hFF;\n"
                       "    endcase\n"
                       "  initial\n"
                       "    for (int i = 0; i < 4; i++) begin\n"
                       "      #1 sel = i;\n"
                       "      #1 $display(\"%h %h\", y, z);\n"
                       "    end\n"
                       "endmodule\n",
                       f),
            "bb 10\naa 20\nbb 30\naa ff\n");
}

TEST(ImplicitSensitivitySim, WakesOnCaseItemExprChange) {
  SimFixture f;
  uint64_t y = RunAndReadVar(f,
                             "module t;\n"
                             "  logic [3:0] state;\n"
                             "  logic [7:0] y;\n"
                             "  always @*\n"
                             "    case (1'b1)\n"
                             "      state[0]: y = 8'h11;\n"
                             "      state[1]: y = 8'h22;\n"
                             "      state[2]: y = 8'h33;\n"
                             "      default:  y = 8'hFF;\n"
                             "    endcase\n"
                             "  initial begin\n"
                             "    state = 4'b0001;\n"
                             "    #5 state = 4'b0100;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "y");
  EXPECT_EQ(y, 0x33u);
}

TEST(ImplicitSensitivitySim, WakesOnConditionalSelectorChange) {
  SimFixture f;
  uint64_t y = RunAndReadVar(f,
                             "module t;\n"
                             "  logic sel;\n"
                             "  logic [7:0] a, b, y;\n"
                             "  always @* y = sel ? a : b;\n"
                             "  initial begin\n"
                             "    a = 8'hAA; b = 8'hBB; sel = 1'b0;\n"
                             "    #5 sel = 1'b1;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "y");
  EXPECT_EQ(y, 0xAAu);
}

TEST(ImplicitSensitivitySim, WakesOnLhsIndexChange) {
  SimFixture f;
  uint64_t y = RunAndReadVar(f,
                             "module t;\n"
                             "  logic [1:0] idx;\n"
                             "  logic v;\n"
                             "  logic [3:0] y;\n"
                             "  always @* y[idx] = v;\n"
                             "  initial begin\n"
                             "    y = 4'b0000; v = 1'b1; idx = 2'd0;\n"
                             "    #5 idx = 2'd2;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "y");
  EXPECT_EQ(y, 0b0101u);
}

TEST(ImplicitSensitivitySim, WakesOnNetOperandChange) {
  SimFixture f;
  uint64_t y = RunAndReadVar(f,
                             "module t;\n"
                             "  logic a;\n"
                             "  wire w;\n"
                             "  logic y;\n"
                             "  assign w = a;\n"
                             "  always @* y = w;\n"
                             "  initial begin\n"
                             "    a = 1'b0;\n"
                             "    #5 a = 1'b1;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "y");
  EXPECT_EQ(y, 1u);
}

TEST(ImplicitSensitivitySim, ProceduralStarWaitsOnImpliedRead) {
  SimFixture f;
  uint64_t x = RunAndReadVar(f,
                             "module t;\n"
                             "  logic c = 1'b0;\n"
                             "  logic x = 1'b0;\n"
                             "  initial begin\n"
                             "    @* x = c;\n"
                             "  end\n"
                             "  initial begin\n"
                             "    #5 c = 1'b1;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "x");
  EXPECT_EQ(x, 1u);
}

TEST(ImplicitSensitivitySim, DoesNotWakeOnPureLhsWrite) {
  SimFixture f;
  uint64_t y = RunAndReadVar(f,
                             "module t;\n"
                             "  logic [7:0] a, y;\n"
                             "  always @* y = a;\n"
                             "  initial begin\n"
                             "    a = 8'h05;\n"
                             "    #5 y = 8'hFF;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "y");
  EXPECT_EQ(y, 0xFFu);
}

TEST(ImplicitSensitivitySim, ParenFormWakesLikeStar) {
  SimFixture f;
  uint64_t y = RunAndReadVar(f,
                             "module t;\n"
                             "  logic [7:0] a, b, y;\n"
                             "  always @(*) y = a | b;\n"
                             "  initial begin\n"
                             "    a = 8'h00; b = 8'h0F;\n"
                             "    #5 a = 8'hF0;\n"
                             "    #5 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                             "y");
  EXPECT_EQ(y, 0xFFu);
}

TEST(ImplicitSensitivitySim, VariableIndexReadWakesOnAnElementWrite) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a[3]; int n = 0; int j = 1;\n"
                       "  always @* n = a[j] + 5;\n"
                       "  initial begin\n"
                       "    #1 a[1] = 1;\n"
                       "    #1 $display(\"n=%0d\", n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=6\n");
}

TEST(ImplicitSensitivitySim, TwoDimensionalVariableIndexReadWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a[2][3]; int n = 0; int i = 1, j = 2;\n"
                       "  always @* n = a[i][j] + 5;\n"
                       "  initial begin\n"
                       "    #1 a[1][2] = 1;\n"
                       "    #1 $display(\"n=%0d\", n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=6\n");
}

TEST(ImplicitSensitivitySim, ANestedStarWaitsOnlyOnItsOwnStatement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a = 0, b = 0, c = 0, d = 0, x;\n"
                       "  always @* begin\n"
                       "    x = a ^ b;\n"
                       "    $display(\"outer %0t\", $time);\n"
                       "    @* x = c ^ d;\n"
                       "    $display(\"inner %0t\", $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 c = 1;\n"
                       "    #1 a = 1;\n"
                       "    #1 d = 1;\n"
                       "    #1 b = 1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "outer 1\ninner 3\nouter 4\n");
}

TEST(ImplicitSensitivitySim, AMethodsObjectWakes) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef enum {A, B, C} e;\n"
          "  class K;\n"
          "    int held;\n"
          "    function new(int v); held = v; endfunction\n"
          "    function int get(); return held; endfunction\n"
          "  endclass\n"
          "  e v = A, x;\n"
          "  string s = \"ab\";\n"
          "  int q[$], m[string];\n"
          "  K h = new(1);\n"
          "  int n, qs, ms, o;\n"
          "  always @* x = v.next();\n"
          "  always @* n = s.len();\n"
          "  always @* qs = q.size();\n"
          "  always @* ms = m.num();\n"
          "  always @* o = h.get();\n"
          "  initial begin\n"
          "    #1 v = B; s = \"abcd\"; q.push_back(7); m[\"k\"] = 1; h = "
          "new(5);\n"
          "    #1 $display(\"%s %0d %0d %0d %0d\", x.name(), n, qs, ms, o);\n"
          "    q.push_back(8); m[\"l\"] = 1;\n"
          "    #1 $display(\"%0d %0d\", qs, ms);\n"
          "  end\n"
          "endmodule\n",
          f),
      "C 4 1 1 5\n2 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitSensitivitySim, OnlyTheNamedObjectWakes) {
  for (const NamedRead& named : kNamedReads) {
    ExpectRunsAt("always @*", named, "2\n");
  }
}

TEST(ImplicitSensitivitySim, OnlyTheUnitsObjectNamedWithItsPrefixWakes) {
  for (const UnitRead& read : kUnitReads) {
    ExpectRunsAt("always @*", read.named, "2\n", read.unit);
  }
}

TEST(ImplicitSensitivitySim, AVariableNamedLikeAPropertyDoesNotWake) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class K;\n"
                       "    int held = 3;\n"
                       "  endclass\n"
                       "  K h = new;\n"
                       "  int held = 0;\n"
                       "  int y;\n"
                       "  always @* begin\n"
                       "    y = h.held;\n"
                       "    $display(\"%0d at %0t\", y, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 held = 1;\n"
                       "    #1 h = new;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 at 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitSensitivitySim, AnElementWriteWakesAStarInsideAProcedure) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int mem [4], grid [2][2];\n"
                       "  int i = 2, j = 1;\n"
                       "  int x, y, z;\n"
                       "  task automatic follow;\n"
                       "    @* z = mem[i];\n"
                       "    $display(\"task %0d at %0t\", z, $time);\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    @* x = mem[i];\n"
                       "    $display(\"mem %0d at %0t\", x, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    @* y = grid[j][i - 1];\n"
                       "    $display(\"grid %0d at %0t\", y, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #6 follow;\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #5 mem[2] = 9;\n"
                       "    #5 grid[1][1] = 7;\n"
                       "    #5 mem[2] = 3;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "mem 9 at 5\ngrid 7 at 10\ntask 3 at 15\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitSensitivitySim, AnElementWriteWakesANestedStar) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int mem [4];\n"
                       "  int a = 0, i = 2, x, y;\n"
                       "  always @* begin\n"
                       "    x = a;\n"
                       "    @* y = mem[i];\n"
                       "    $display(\"%0d at %0t\", y, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 a = 1;\n"
                       "    #1 mem[2] = 9;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "9 at 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitSensitivitySim, AStaticPropertyNamedThroughItsClassWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  class Q;\n"
                       "    static int s = 1;\n"
                       "  endclass\n"
                       "endpackage\n"
                       "module t;\n"
                       "  class B;\n"
                       "    static int s = 1;\n"
                       "  endclass\n"
                       "  class D extends B;\n"
                       "  endclass\n"
                       "  int x, y, z, w;\n"
                       "  always @* x = B::s;\n"
                       "  always @* y = D::s;\n"
                       "  always @* z = pk::Q::s;\n"
                       "  initial begin\n"
                       "    @* w = B::s;\n"
                       "    $display(\"inner %0d at %0t\", w, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 B::s = 5;\n"
                       "    pk::Q::s = 6;\n"
                       "    #1 $display(\"%0d %0d %0d\", x, y, z);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "inner 5 at 1\n5 5 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitSensitivitySim, AnElementOfAStaticPropertyWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    static int q[$];\n"
                       "    static int a[2];\n"
                       "    static int aa[int];\n"
                       "    static int other;\n"
                       "  endclass\n"
                       "  int n, x, k;\n"
                       "  always @* begin\n"
                       "    n = C::q.size();\n"
                       "    $display(\"q %0d at %0t\", n, $time);\n"
                       "  end\n"
                       "  always @* begin\n"
                       "    x = C::a[1];\n"
                       "    $display(\"a %0d at %0t\", x, $time);\n"
                       "  end\n"
                       "  always @* begin\n"
                       "    k = C::aa.num();\n"
                       "    $display(\"aa %0d at %0t\", k, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 C::q.push_back(7);\n"
                       "    #1 C::a[1] = 4;\n"
                       "    #1 C::aa[9] = 0;\n"
                       "    #1 C::other = 1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "q 1 at 1\na 4 at 2\naa 1 at 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitSensitivitySim, AStaticQueueOfQueuesOrTwoDimensionalArrayWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class Q;\n"
                       "    static int qq[$][$];\n"
                       "  endclass\n"
                       "  class M;\n"
                       "    static int m[2][2];\n"
                       "  endclass\n"
                       "  int q1[$] = '{7, 8};\n"
                       "  int n, x;\n"
                       "  always @* begin\n"
                       "    n = Q::qq.size();\n"
                       "    $display(\"qq %0d at %0t\", n, $time);\n"
                       "  end\n"
                       "  always @* begin\n"
                       "    x = M::m[1][0];\n"
                       "    $display(\"m %0d at %0t\", x, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 Q::qq.push_back(q1);\n"
                       "    #1 M::m[1][0] = 5;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "qq 1 at 1\nm 5 at 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
