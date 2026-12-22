#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_sdf_design.h"
#include "fixture_simulator.h"
#include "helpers_sdf_delay_mapping.h"
#include "helpers_sdf_primitive_drivers.h"
#include "parser/ast_specify.h"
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

const char* const kBothEdgesDesign =
    "module e(input clk, input d, output q);\n"
    "  specify\n"
    "    (posedge clk => (q +: d)) = 3;\n"
    "    (negedge clk => (q -: d)) = 4;\n"
    "  endspecify\n"
    "endmodule\n";

uint64_t RiseFromEdge(const SpecifyManager& mgr, SpecifyEdge edge) {
  for (const auto& pd : mgr.GetPathDelays()) {
    if (pd.src_port == "clk" && pd.edge == edge) return pd.delays[0];
  }
  return 0;
}

TEST(SdfDelayMapping, IopathFromANegedgeReachesOnlyTheNegedgePath) {
  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(BuildSpecifyFromSource(kBothEdgesDesign, f, mgr));

  EXPECT_TRUE(AnnotateFileOnto(DelaySdf("(IOPATH (negedge clk) q (9))"), mgr)
                  .warnings.empty());
  EXPECT_EQ(RiseFromEdge(mgr, SpecifyEdge::kNegedge), 9u);
  EXPECT_EQ(RiseFromEdge(mgr, SpecifyEdge::kPosedge), 3u);
}

TEST(SdfDelayMapping, IopathOnATransitionWarnsAndTheNextEntryLands) {
  for (const char* transition : {"01", "10", "0z", "z1", "1z", "z0"}) {
    SCOPED_TRACE(transition);
    SimFixture f;
    SpecifyManager mgr;
    ASSERT_TRUE(BuildSpecifyFromSource(kBothEdgesDesign, f, mgr));

    const SdfAnnotationResult kResult =
        AnnotateFileOnto(DelaySdf(std::string("(IOPATH (") + transition +
                                  " clk) q (9)) (IOPATH (negedge clk) q (8))"),
                         mgr);
    ASSERT_EQ(kResult.warnings.size(), 1u);
    EXPECT_NE(kResult.warnings[0].find("IOPATH"), std::string::npos);
    EXPECT_EQ(RiseFromEdge(mgr, SpecifyEdge::kNegedge), 8u);
  }
}

void ExpectOneWarningAndOnlyBToZ(const std::string& entry,
                                 const std::string& warned) {
  SCOPED_TRACE(entry);
  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(BuildSpecifyFromSource(kDesign, f, mgr));

  const SdfAnnotationResult kResult =
      AnnotateFileOnto(DelaySdf(entry + " (IOPATH b z (8))"), mgr);
  ASSERT_EQ(kResult.warnings.size(), 1u);
  EXPECT_NE(kResult.warnings[0].find(warned), std::string::npos)
      << kResult.warnings[0];
  EXPECT_EQ(IfMode(mgr)->delays[0], 21u);
  EXPECT_EQ(IfNotMode(mgr)->delays[0], 22u);
  EXPECT_EQ(Ifnone(mgr)->delays[0], 23u);
  EXPECT_EQ(BToZ(mgr)->delays[0], 8u);
}

TEST(SdfDelayMapping, ParenthesizedConditionReachesNoPathOfAnotherCondition) {
  ExpectOneWarningAndOnlyBToZ("(COND (mode && clk) (IOPATH a y (9)))", "COND");
  ExpectOneWarningAndOnlyBToZ("(COND mode && (clk | d) (IOPATH a y (9)))",
                              "COND");
}

TEST(SdfDelayMapping, ConditionHoldingNoIopathReachesNothing) {
  ExpectOneWarningAndOnlyBToZ("(COND mode)", "COND");
  ExpectOneWarningAndOnlyBToZ("(CONDELSE)", "CONDELSE");
  ExpectOneWarningAndOnlyBToZ("(COND mode (PORT a (5)) (IOPATH a y (9)))",
                              "COND");
  ExpectOneWarningAndOnlyBToZ("(CONDELSE (PORT a (5)) (IOPATH a y (9)))",
                              "CONDELSE");
}

TEST(SdfDelayMapping, IopathFromAPortBelowAnInstanceReachesNothing) {
  ExpectOneWarningAndOnlyBToZ("(IOPATH u[1].a y (9))", "u[1].a");
}

}  // namespace
