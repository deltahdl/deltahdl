#include <gtest/gtest.h>

#include <cstddef>
#include <cstdio>
#include <sstream>
#include <string>

#include "fixture_sdf_design.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_sdf_one_cell_design.h"
#include "helpers_temp_file.h"

using namespace delta;

namespace {

std::size_t LogEntryCount(const std::string& path) {
  std::istringstream log(SlurpFile(path));
  std::size_t lines = 0;
  std::string line;
  while (std::getline(log, line)) {
    if (!line.empty()) ++lines;
  }
  return lines;
}

std::string WriteTempFile(const std::string& name, const std::string& text) {
  const std::string kPath = std::string("/tmp/delta_c32_09_") + name;
  SeedFile(kPath, text);
  return kPath;
}

std::string CellRecord(const std::string& instance, const std::string& delay) {
  return " (CELL (CELLTYPE \"timed_cell\") (INSTANCE " + instance +
         ") (DELAY (ABSOLUTE (IOPATH A Z (" + delay + ")))))";
}

std::string DelayFile(const std::string& cells) {
  return "(DELAYFILE" + cells + ")";
}

std::string TripleSdf() { return DelayFile(CellRecord("top/a", "1:2:3")); }

TEST(SdfAnnotateTask, UnreadableSdfFileIsReportedAndLeavesTheDesignAlone) {
  SdfDesign d;
  ASSERT_TRUE(BuildAndRun(
      d, OneCellDesign("\"/tmp/delta_c32_09_absent_dir/none.sdf\"")));
  EXPECT_EQ(DelayIn(d, "a."), kDeclaredDelay);
  EXPECT_GT(WarningCount(d.f.diag), 0u);
}

TEST(SdfAnnotateTask, ConfigFileThatCannotBeReadIsReported) {
  const std::string kSdf = WriteTempFile("cfg_unread.sdf", TripleSdf());
  const std::string kFolder = testing::TempDir();
  const std::string kSrc =
      OneCellDesign("\"" + kSdf + "\", , \"" + kFolder + "\"");
  SdfDesign d;
  ASSERT_TRUE(BuildAndRun(d, kSrc));
  EXPECT_TRUE(ReportedWarning(d.f.diag.Diagnostics(),
                              "unable to read configuration file " + kFolder,
                              LineHolding(kSrc, "$sdf_annotate"), "32.9"));
}

TEST(SdfAnnotateTask, UnwritableLogFileIsReported) {
  const std::string kSdf =
      WriteTempFile("log_absent.sdf", DelayFile(CellRecord("top/a", "28")));
  SdfDesign d;
  ASSERT_TRUE(BuildAndRun(
      d, OneCellDesign("\"" + kSdf +
                       "\", , , \"/tmp/delta_c32_09_absent_dir/run.log\"")));
  EXPECT_EQ(DelayIn(d, "a."), 28u);
  EXPECT_GT(WarningCount(d.f.diag), 0u);
}

TEST(SdfAnnotateTask, TwoCallsNamingOneLogFileBothContributeEntries) {
  const std::string kSdf1 =
      WriteTempFile("logged_a.sdf",
                    "(DELAYFILE (CELL (CELLTYPE \"timed_cell\") (INSTANCE "
                    "top/a) (DELAY (ABSOLUTE (IOPATH A Z (10))"
                    " (IOPATH B Z (11))))))");
  const std::string kSdf2 =
      WriteTempFile("logged_b.sdf", DelayFile(CellRecord("top/a", "12")));
  const std::string kLog = std::string("/tmp/delta_c32_09_two_calls.log");
  std::remove(kLog.c_str());

  SdfDesign d;
  ASSERT_TRUE(BuildAndRun(
      d,
      OneCellSource("", "begin\n    $sdf_annotate(\"" + kSdf1 + "\", , , \"" +
                            kLog + "\");\n    $sdf_annotate(\"" + kSdf2 +
                            "\", , , \"" + kLog + "\");\n  end")));

  EXPECT_EQ(LogEntryCount(kLog), 3u);
  std::remove(kLog.c_str());
}

}  // namespace
