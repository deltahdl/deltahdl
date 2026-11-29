#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string NotImplemented(const std::string& name) {
  return name + " is not a system task or system function this tool implements";
}

TEST(FileOutputTasks, FmonitorOnWithNoArgumentIsNotATask) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  initial $fmonitoron;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), NotImplemented("$fmonitoron"),
                            2, "20.1"));
}

TEST(FileOutputTasks, FmonitorOnWithADescriptorIsNotATask) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  integer fd;\n"
      "  initial $fmonitoron(fd);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), NotImplemented("$fmonitoron"),
                            3, "20.1"));
}

TEST(FileOutputTasks, FmonitorOffWithNoArgumentIsNotATask) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  initial $fmonitoroff;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            NotImplemented("$fmonitoroff"), 2, "20.1"));
}

TEST(FileOutputTasks, FmonitorOffWithADescriptorIsNotATask) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  integer fd;\n"
      "  initial $fmonitoroff(fd);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            NotImplemented("$fmonitoroff"), 3, "20.1"));
}

TEST(FileOutputTasks, MonitorOnAndMonitorOffAreTasks) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  initial begin $monitoroff; $monitoron; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
