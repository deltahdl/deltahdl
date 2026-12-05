#include <gtest/gtest.h>

#include "fixture_sdf_design.h"
#include "fixture_simulator.h"
#include "helpers_sdf_delay_mapping.h"
#include "helpers_sdf_primitive_drivers.h"
#include "simulator/sdf_parser.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"

using namespace delta;

namespace {

TEST(GateDriverRegistration, RunningADesignRegistersItsGatesDriver) {
  SdfDesign design;
  SpecifyManager* mgr =
      ManagerOfRun(design,
                   "module gate_holder(output logic hold_out);\n"
                   "  logic hold_in0;\n"
                   "  logic hold_in1;\n"
                   "  and #7 g_held(hold_out, hold_in0, hold_in1);\n"
                   "endmodule\n");
  ASSERT_NE(mgr, nullptr);
  SdfFile file;
  ASSERT_TRUE(ParseSdf(
      "(DELAYFILE (CELL (CELLTYPE \"gate_holder\") (INSTANCE gate_holder)"
      " (DELAY (INCREMENT (DEVICE hold_out (0))))))",
      file));
  AnnotateSdfToManager(file, *mgr, SdfMtm::kTypical);

  const PrimitiveDriver* held = DriverFound(*mgr, "", "hold_out");
  ASSERT_NE(held, nullptr);
  EXPECT_EQ(held->delays[kRiseSlot], 7u);
}

TEST(SdfDelayMapping, ConditionalIopathReachesEveryPathWithItsCondition) {
  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(BuildSpecifyFromSource(
      "module k(input clk, input en, input d, output q);\n"
      "  specify\n"
      "    if (en) (posedge clk => (q +: d)) = 3;\n"
      "    if (en) (negedge clk => (q -: d)) = 4;\n"
      "  endspecify\n"
      "endmodule\n",
      f, mgr));

  AnnotateFileOnto(DelaySdf("(COND en (IOPATH clk q (9)))"), mgr);

  int reached = 0;
  for (const auto& pd : mgr.GetPathDelays()) {
    if (pd.src_port == "clk" && pd.dst_port == "q") {
      EXPECT_EQ(pd.delays[0], 9u);
      ++reached;
    }
  }
  EXPECT_EQ(reached, 2);
}

}  // namespace
