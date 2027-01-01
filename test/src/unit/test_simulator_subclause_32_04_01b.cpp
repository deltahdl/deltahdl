#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_sdf_design.h"
#include "fixture_sdf_instance_pair.h"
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

const char* const kConditionalCell =
    "  specify\n"
    "    if (en) (a => y) = 3;\n"
    "    if (en) (a => z) = 4;\n"
    "    if (!en) (a => y) = 5;\n"
    "    if (en) (posedge clk => (z +: a)) = 6;\n"
    "    if (en) (negedge clk => (z +: a)) = 7;\n"
    "    if (en) (b => q[0]) = 8;\n"
    "    if (en) (b => q[1]) = 9;\n"
    "    ifnone (a => y) = 2;\n"
    "  endspecify\n";

void ExpectRisesInV(const std::string& sections, const std::string& rises) {
  SCOPED_TRACE(sections);
  SdfInstancePair run(kConditionalCell);
  ASSERT_TRUE(run.Built());
  run.Annotate("v.", sections);
  EXPECT_TRUE(run.warnings.empty());
  EXPECT_EQ(run.Rises("v."), rises);
  EXPECT_EQ(run.Rises("u."), "3 4 5 6 7 8 9 2 ");
}

TEST(SdfPathMapping, AnAbsoluteEntryReachesOnlyThePathItNames) {
  ExpectRisesInV(AbsoluteDelays("(COND en (IOPATH a y (30)))"),
                 "30 4 5 6 7 8 9 2 ");
  ExpectRisesInV(AbsoluteDelays("(COND en (IOPATH (posedge clk) z (30)))"),
                 "3 4 5 30 7 8 9 2 ");
  ExpectRisesInV(AbsoluteDelays("(COND en (IOPATH b q[1] (30)))"),
                 "3 4 5 6 7 8 30 2 ");
  ExpectRisesInV(AbsoluteDelays("(CONDELSE (IOPATH a y (30)))"),
                 "3 4 5 6 7 8 9 30 ");
  ExpectRisesInV(AbsoluteDelays("(IOPATH b q[1] (30))"), "3 4 5 6 7 8 30 2 ");
}

TEST(SdfPathMapping, AnIncrementReachesOnlyThePathItNames) {
  ExpectRisesInV(IncrementDelays("(COND en (IOPATH a y (10)))"),
                 "13 4 5 6 7 8 9 2 ");
  ExpectRisesInV(IncrementDelays("(COND en (IOPATH (posedge clk) z (10)))"),
                 "3 4 5 16 7 8 9 2 ");
  ExpectRisesInV(IncrementDelays("(COND en (IOPATH b q[1] (10)))"),
                 "3 4 5 6 7 8 19 2 ");
  ExpectRisesInV(IncrementDelays("(CONDELSE (IOPATH a y (10)))"),
                 "3 4 5 6 7 8 9 12 ");
  ExpectRisesInV(IncrementDelays("(IOPATH b q[1] (10))"), "3 4 5 6 7 8 19 2 ");
}

TEST(SdfPathMapping, AnIncrementNamingNoDeclaredPathWarns) {
  for (const char* entry :
       {"(COND !en (IOPATH a z (10)))", "(IOPATH b y (10))"}) {
    SCOPED_TRACE(entry);
    SdfInstancePair run(kConditionalCell);
    ASSERT_TRUE(run.Built());
    run.Annotate("v.", IncrementDelays(entry));
    EXPECT_EQ(run.warnings.size(), 1u);
    EXPECT_EQ(run.Rises("v."), "3 4 5 6 7 8 9 2 ");
  }
}

TEST(SdfDeviceMapping, AnInstanceOperandReachesThatInstancesPaths) {
  SdfInstancePair run(
      "  specify\n"
      "    (a => y) = 3;\n"
      "    (a => z) = 4;\n"
      "  endspecify\n");
  ASSERT_TRUE(run.Built());
  run.Annotate("", AbsoluteDelays("(DEVICE v (30))"));
  EXPECT_TRUE(run.warnings.empty());
  EXPECT_EQ(run.Rises("v."), "30 30 ");
  EXPECT_EQ(run.Rises("u."), "3 4 ");

  run.Annotate("", AbsoluteDelays("(DEVICE v/z (40))"));
  EXPECT_TRUE(run.warnings.empty());
  EXPECT_EQ(run.Rises("v."), "30 40 ");
  EXPECT_EQ(run.Rises("u."), "3 4 ");
}

TEST(SdfDeviceMapping, AnInstanceOperandReachesGatesThatDriveItsOutputs) {
  SdfInstancePair run(
      "  wire n;\n"
      "  buf #3 g1(n, a);\n"
      "  buf #4 g2(y, n);\n"
      "  buf #5 g3(z, b);\n");
  ASSERT_TRUE(run.Built());
  run.Annotate("", AbsoluteDelays("(DEVICE v (30)) (DEVICE v/z (40))"));
  EXPECT_TRUE(run.warnings.empty());

  const PrimitiveDriver* of_y = DriverFound(*run.mgr, "v.", "y");
  const PrimitiveDriver* of_z = DriverFound(*run.mgr, "v.", "z");
  ASSERT_NE(of_y, nullptr);
  ASSERT_NE(of_z, nullptr);
  EXPECT_EQ(of_y->delays[kRiseSlot], 30u);
  EXPECT_EQ(of_z->delays[kRiseSlot], 40u);
  EXPECT_EQ(DriverFound(*run.mgr, "v.", "n"), nullptr);
  EXPECT_EQ(DriverFound(*run.mgr, "u.", "y"), nullptr);
  EXPECT_EQ(DriverFound(*run.mgr, "u.", "z"), nullptr);
}

TEST(SdfDeviceMapping, AGateBehindAnExplicitPortDrivesAnOutput) {
  for (const char* design :
       {R"(module gates(.v(y), .u({p, q}), .i(a));
  output y, p, q;
  input a;
  wire n;
  buf #3 g1(n, a);
  buf #4 g2(y, n);
  buf #5 g3(p, a);
  buf #6 g4(q, a);
endmodule
)",
        R"(module gates(output .v(y), output .u({p, q}), input .i(a));
  wire y, p, q, a, n;
  buf #3 g1(n, a);
  buf #4 g2(y, n);
  buf #5 g3(p, a);
  buf #6 g4(q, a);
endmodule
)"}) {
    SCOPED_TRACE(design);
    SdfDesign held;
    SpecifyManager* mgr = ManagerOfRun(held, design);
    ASSERT_NE(mgr, nullptr);
    SdfFile file;
    ASSERT_TRUE(
        ParseSdf("(DELAYFILE (CELL (CELLTYPE \"gates\") (INSTANCE gates)"
                 " (DELAY (ABSOLUTE (DEVICE (30))))))",
                 file));
    AnnotateSdfToManager(file, *mgr, SdfMtm::kTypical);
    for (const char* output : {"y", "p", "q"}) {
      SCOPED_TRACE(output);
      const PrimitiveDriver* driver = DriverFound(*mgr, "", output);
      ASSERT_NE(driver, nullptr);
      EXPECT_EQ(driver->delays[kRiseSlot], 30u);
    }
    EXPECT_EQ(DriverFound(*mgr, "", "n"), nullptr);
  }
}

}  // namespace
