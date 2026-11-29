#include <gtest/gtest.h>

#include <string>

#include "fixture_sdf_design.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_sdf_one_cell_design.h"

using namespace delta;

namespace {

TEST(SdfAnnotateTask, CallWithNoSdfFileOperandIsReportedAndAnnotatesNothing) {
  const std::string kSrc = OneCellDesign("");
  SdfDesign d;
  ASSERT_TRUE(BuildAndRun(d, kSrc));
  EXPECT_TRUE(ReportedError(d.f.diag.Diagnostics(),
                            "$sdf_annotate requires an SDF file name",
                            LineHolding(kSrc, "$sdf_annotate"), "32.9"));
  EXPECT_EQ(DelayIn(d, "a."), kDeclaredDelay);
}

TEST(SdfAnnotateTask, CallWithAnEmptySdfFileSlotIsReportedAndAnnotatesNothing) {
  const std::string kSrc = OneCellDesign(", top.a");
  SdfDesign d;
  ASSERT_TRUE(BuildAndRun(d, kSrc));
  EXPECT_TRUE(ReportedError(d.f.diag.Diagnostics(),
                            "$sdf_annotate requires an SDF file name",
                            LineHolding(kSrc, "$sdf_annotate"), "32.9"));
  EXPECT_EQ(DelayIn(d, "a."), kDeclaredDelay);
}

TEST(SdfAnnotateTask, MissingSdfFileNames32_9) {
  const std::string kSrc = OneCellDesign("\"\"");
  SdfDesign d;
  ASSERT_TRUE(BuildAndRun(d, kSrc));
  EXPECT_TRUE(ReportedError(d.f.diag.Diagnostics(), "requires an SDF file name",
                            LineHolding(kSrc, "$sdf_annotate"), "32.9"));
}

}  // namespace
