#include <gtest/gtest.h>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "parser/ast_stmt.h"

using namespace delta;

namespace {

TEST(ClockResolution, ExplicitAssertionClockSupersedesDefaultClocking) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, clk;\n"
      "  default clocking dc @(negedge clk);\n"
      "  endclocking\n"
      "  assert property (@(posedge clk) a);\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_FALSE(design->top_modules.empty());
  const RtlirModule* mod = design->top_modules[0];
  bool clocked_on_explicit = false;
  for (const auto& p : mod->processes) {
    if (p.kind == RtlirProcessKind::kAlwaysFF && p.sensitivity.size() == 1 &&
        p.sensitivity[0].edge == Edge::kPosedge &&
        p.sensitivity[0].signal != nullptr &&
        p.sensitivity[0].signal->text == "clk") {
      clocked_on_explicit = true;
    }
  }
  EXPECT_TRUE(clocked_on_explicit);
}

}  // namespace
