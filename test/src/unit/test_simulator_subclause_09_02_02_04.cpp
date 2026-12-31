#include <gtest/gtest.h>

#include <format>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(AlwaysFFSimulation, TriggersOnPosedgeClock) {
  SimFixture f;
  auto* q = RunAndFindVar(
      "module t;\n"
      "  logic clk, d, q;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    d = 1;\n"
      "    #1 clk = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always_ff @(posedge clk) q <= d;\n"
      "endmodule\n",
      f, "q");
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(q->value.ToUint64(), 1u);
}

TEST(AlwaysFFSimulation, AsyncResetPattern) {
  SimFixture f;
  auto* q = RunAndFindVar(
      "module t;\n"
      "  logic clk, rst, d;\n"
      "  logic [7:0] q;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    rst = 1;\n"
      "    d = 1;\n"
      "    #1 rst = 0;\n"
      "    #1 clk = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always_ff @(posedge clk or posedge rst)\n"
      "    if (rst) q <= 8'h00;\n"
      "    else q <= {7'b0, d};\n"
      "endmodule\n",
      f, "q");
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(q->value.ToUint64(), 1u);
}

TEST(AlwaysFFSimulation, NonblockingAssignSemantics) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a = 8'h11, b = 8'h22;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    #1 clk = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always_ff @(posedge clk) begin\n"
      "    a <= b;\n"
      "    b <= a;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();

  auto* a = f.ctx.FindVariable("a");
  auto* b = f.ctx.FindVariable("b");
  ASSERT_NE(a, nullptr);
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 0x22u);
  EXPECT_EQ(b->value.ToUint64(), 0x11u);
}

TEST(AlwaysFFSimulation, IffGuardedEdgeGatesCapture) {
  SimFixture f;
  auto* q = RunAndFindVar(
      "module t;\n"
      "  logic clk, en;\n"
      "  logic [7:0] d, q = 8'h00;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    en  = 1;\n"
      "    d   = 8'h11;\n"
      "    #1 clk = 1;\n"
      "    #1 clk = 0;\n"
      "       en  = 0;\n"
      "       d   = 8'h22;\n"
      "    #1 clk = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always_ff @(posedge clk iff en) q <= d;\n"
      "endmodule\n",
      f, "q");
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(q->value.ToUint64(), 0x11u);
}

TEST(AlwaysFFSimulation, EachEventControlStoresAtTheEdgesItNames) {
  constexpr const char* kStoredBy[][2] = {
      {"posedge clk", "1 1 3 3\n"},
      {"negedge clk", "x 2 2 2\n"},
      {"edge clk", "1 2 3 3\n"},
      {"posedge clk or negedge rst_n", "1 1 3 0\n"}};
  for (const auto& [kEdges, kStored] : kStoredBy) {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format("module t;\n"
                                     "  logic clk = 0, rst_n = 1;\n"
                                     "  logic [7:0] d, q;\n"
                                     "  always_ff @({})\n"
                                     "    if (!rst_n) q <= 0;\n"
                                     "    else q <= d;\n"
                                     "  initial begin\n"
                                     "    #1 d = 1; clk = 1;\n"
                                     "    #1 $write(\"%0d \", q);\n"
                                     "    d = 2; clk = 0;\n"
                                     "    #1 $write(\"%0d \", q);\n"
                                     "    d = 3; clk = 1;\n"
                                     "    #1 $write(\"%0d \", q);\n"
                                     "    rst_n = 0;\n"
                                     "    #1 $display(\"%0d\", q);\n"
                                     "  end\n"
                                     "endmodule\n",
                                     kEdges),
                         f),
              kStored)
        << kEdges;
  }
}

}  // namespace
