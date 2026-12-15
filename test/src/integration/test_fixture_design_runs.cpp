#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include <string>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "elaborator/separate_compilation_bind.h"
#include "fixture_config_run.h"
#include "fixture_diagnosed.h"
#include "fixture_library_command_line.h"
#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"
#include "fixture_vcd_dump_run.h"
#include "helpers_bound_from_library.h"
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

constexpr const char* kUnparseable =
    "module top;\n"
    "  logic x\n"
    "endmodule\n";
constexpr const char* kUnreadError = "line 3: expected ';', got 'endmodule'";

void CompileALibrarySourceNobodyReads(const std::string& source) {
  ScratchDir tmp;
  LibraryCommandLine h;
  EXPECT_FALSE(h.Compile({tmp.Write("top.v", source)}));
}

TEST(LibraryCommandLineRun, ASourcesErrorNobodyReadsFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(CompileALibrarySourceNobodyReads(kUnparseable),
                          kUnreadError);
}

void PrecompileASourceNobodyReads(const std::string& source) {
  ScratchDir tmp;
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Arena arena;
  SeparateCompilationBinder binder(mgr, arena, diag);
  EXPECT_EQ(BoundFromALibrary(tmp, {source}, "key", binder), nullptr);
}

TEST(PrecompiledLibraryRun, ASourcesErrorNobodyReadsFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(PrecompileASourceNobodyReads(kUnparseable),
                          kUnreadError);
}

}  // namespace
