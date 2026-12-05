#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_specify_path_lookup.h"
#include "simulator/sim_context.h"
#include "simulator/specify.h"

using namespace delta;

namespace {

TEST(SimplePathDeclarationRun,
     ParallelAndFullPathsOfOneBlockAreBothRegistered) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t(input in1, input in2, output out1, output out2);\n"
      "  specify\n"
      "    (in1 => out1) = 5;\n"
      "    (in2 *> out2) = 8;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  const SpecifyManager* mgr = f.ctx.GetSpecifyManager();
  ASSERT_NE(mgr, nullptr);

  EXPECT_EQ(mgr->GetPathDelays().size(), 2u);
  EXPECT_EQ(RiseDelayBetween(*mgr, "in1", "out1"), 5u);
  EXPECT_EQ(RiseDelayBetween(*mgr, "in2", "out2"), 8u);
}

}  // namespace
