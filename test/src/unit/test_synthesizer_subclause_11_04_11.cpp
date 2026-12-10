#include <gtest/gtest.h>

#include <cstdint>

#include "fixture_synthesizer.h"
#include "helpers_synth_assign.h"
#include "helpers_synth_select.h"
#include "synthesizer/aig.h"
#include "synthesizer/synth_lower.h"

using namespace delta;

namespace {

TEST(SynthLower, AssignTernaryMux) {
  SynthFixture f;
  auto* mod = ElaborateSrc(f,
                           "module m(input sel, input a, input b, output y);\n"
                           "  assign y = sel ? a : b;\n"
                           "endmodule");
  ASSERT_NE(mod, nullptr);
  SynthLower synth(f.arena, f.diag);
  auto* aig = synth.Lower(mod);
  ASSERT_NE(aig, nullptr);
  EXPECT_EQ(aig->inputs.size(), 3);
  EXPECT_EQ(aig->outputs.size(), 1);
}

TEST(SynthLower, NestedTernaryMux) {
  SynthFixture f;
  auto* mod = ElaborateSrc(f,
                           "module m(input s1, input s0, input a, input b,\n"
                           "         input c, output y);\n"
                           "  assign y = s1 ? (s0 ? a : b) : c;\n"
                           "endmodule");
  ASSERT_NE(mod, nullptr);
  SynthLower synth(f.arena, f.diag);
  auto* aig = synth.Lower(mod);
  ASSERT_NE(aig, nullptr);
  EXPECT_EQ(aig->inputs.size(), 5);
  EXPECT_EQ(aig->outputs.size(), 1);
}

TEST(SynthLower, TernaryMuxWideBus) {
  SynthFixture f;
  auto* mod = ElaborateSrc(
      f,
      "module m(input sel, input [7:0] a, input [7:0] b, output [7:0] y);\n"
      "  assign y = sel ? a : b;\n"
      "endmodule");
  ASSERT_NE(mod, nullptr);
  SynthLower synth(f.arena, f.diag);
  auto* aig = synth.Lower(mod);
  ASSERT_NE(aig, nullptr);
  EXPECT_EQ(aig->outputs.size(), 8);
}

TEST(SynthLower, ChainedTernaryPriorityMux) {
  ExpectSelChoosesAmongThreeSources(
      "module m(input [1:0] sel, input a, input b, input c, output y);\n"
      "  assign y = (sel == 2'd0) ? a : (sel == 2'd1) ? b : c;\n"
      "endmodule");
}

TEST(ConditionalOperatorSynthesis, ANonzeroConditionSelectsTheFirstArm) {
  ExpectAssignSweep(
      ModuleAssigning("input [3:0] a, input [3:0] b", "a ? b : 4'd0"), 16,
      [](uint64_t a, uint64_t b) -> uint64_t { return a != 0 ? b : 0; });
}

TEST(ConditionalOperatorSynthesis, TheConditionIsSizedByItself) {
  ExpectAssignSweep(ModuleAssigningTo("output logic [7:0] y", "input [3:0] a",
                                      "(a << 1) ? 8'd1 : 8'd0"),
                    1, [](uint64_t a, uint64_t) -> uint64_t {
                      return ((a << 1U) & 0xFu) != 0 ? 1 : 0;
                    });
}

}  // namespace
