#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include <string>

#include "fixture_config_run.h"
#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"
#include "fixture_vcd_dump_run.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kNoTop =
    "module top;\n"
    "  missing_cell u();\n"
    "endmodule\n";

using VcdDumpRunDesign = VcdDumpRunTestBase;

TEST_F(VcdDumpRunDesign, ADesignThatDoesNotElaborateFailsTheCase) {
  SimFixture f;
  EXPECT_NONFATAL_FAILURE(RunVcdDump(f, "", {}),
                          "the source gave no design to run");
}

TEST(ConfiguredDesignRun, ASourceThatIsNotAddedFailsTheCase) {
  ScratchDir tmp;
  BoundDesign design;
  EXPECT_NONFATAL_FAILURE(
      RunConfiguredDesign(tmp, design, "config cfg\nendconfig\n", "cfg"),
      "config cfg\nendconfig\n");
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(),
                            "expected ';', got 'endconfig'", 2, "33.4.1"));
}

TEST(ConfiguredDesignRun, AConfigurationOfAnotherNameFailsTheCase) {
  ScratchDir tmp;
  BoundDesign design;
  EXPECT_NONFATAL_FAILURE(
      RunConfiguredDesign(
          tmp, design,
          std::string(kNoTop) + "config cfg;\n  design top;\nendconfig\n",
          "other"),
      "no configuration is named other");
}

TEST(ConfiguredDesignRun, AConfigurationThatDoesNotElaborateFailsTheCase) {
  ScratchDir tmp;
  BoundDesign design;
  EXPECT_NONFATAL_FAILURE(
      RunConfiguredDesign(tmp, design,
                          "config cfg;\n  design nowhere;\nendconfig\n", "cfg"),
      "the source gave no design to run");
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(),
                            "design cell 'nowhere' not found in library", 2,
                            "33.4.1.1"));
}

}  // namespace
