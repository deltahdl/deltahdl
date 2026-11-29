#include <gtest/gtest.h>

#include <cstddef>
#include <fstream>
#include <ios>
#include <string>

#include "common/diagnostic.h"
#include "fixture_sdf_design.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string AnnotatedTop(const std::string& sdf_text) {
  const std::string kPath = "/tmp/delta_c32_03_annotated.sdf";
  std::ofstream(kPath, std::ios::trunc) << sdf_text;
  return "module t(input a, output y);\n"
         "  specify\n"
         "    (a => y) = 21;\n"
         "  endspecify\n"
         "endmodule\n"
         "module top;\n"
         "  wire a, y;\n"
         "  t u1(a, y);\n"
         "  initial $sdf_annotate(\"" +
         kPath +
         "\");\n"
         "endmodule\n";
}

std::size_t WarningCount(const SdfDesign& d) {
  std::size_t count = 0;
  for (const Diagnostic& diag : d.f.diag.Diagnostics()) {
    if (diag.severity == DiagSeverity::kWarning) ++count;
  }
  return count;
}

TEST(SdfAnnotator, TimingenvLoadedByTheTaskReportsNothing) {
  SdfDesign d;
  ASSERT_TRUE(d.Lower(AnnotatedTop(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (TIMINGENV (PATHCONSTRAINT a y (10)) (PERIODCONSTRAINT a (20)))))")));
  d.f.scheduler.Run();
  EXPECT_EQ(WarningCount(d), 0u);
  EXPECT_FALSE(d.f.has_errors);
}

TEST(SdfAnnotator, DISABLED_UnannotatableDataLoadedByTheTaskIsWarnedAtTheCall) {
  const std::string kSrc = AnnotatedTop(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (DELAY (ABSOLUTE (IOPATH y a (3))))))");
  SdfDesign d;
  ASSERT_TRUE(d.Lower(kSrc));
  d.f.scheduler.Run();
  ASSERT_EQ(WarningCount(d), 1u);
  EXPECT_TRUE(ReportedWarning(d.f.diag.Diagnostics(), "IOPATH",
                              LineHolding(kSrc, "$sdf_annotate"), "32.3"));
}

}  // namespace
