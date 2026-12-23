#include <gtest/gtest.h>

#include <filesystem>
#include <string>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "driver/precompile_run.h"
#include "driver/protect_license_libraries.h"
#include "driver/source_units.h"
#include "fixture_diagnosed.h"
#include "fixture_library_command_line.h"
#include "fixture_scratch_dir.h"

using namespace delta;

namespace {

std::string DirectoryReport(const std::filesystem::path& dir) {
  return "error: cannot read file '" + dir.string() + "': Is a directory\n";
}

TEST(SourceFileOnTheCommandLine, DirectoryStopsARunOfOneCompilationUnit) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library rtlLib src/*.v;\n");
  tmp.Write("src/real.v",
            "module real_cell;\n"
            "endmodule\n");
  auto dir = tmp.dir / "src";

  LibraryCommandLine h;
  ASSERT_TRUE(h.LoadMap(tmp.dir / "lib.map"));
  testing::internal::CaptureStderr();
  bool compiled = h.Compile({dir});
  std::string err = testing::internal::GetCapturedStderr();
  EXPECT_FALSE(compiled);
  EXPECT_EQ(err, DirectoryReport(dir));
  EXPECT_EQ(h.unit, nullptr);
}

TEST(SourceFileOnTheCommandLine, DirectoryStopsARunOfOneUnitPerFile) {
  ScratchDir tmp;
  auto first = tmp.Write("first.sv",
                         "module first;\n"
                         "endmodule\n");
  tmp.Write("sources/inner.sv",
            "module inner;\n"
            "endmodule\n");
  auto dir = tmp.dir / "sources";

  CliOptions opts;
  opts.source_files = {first.string(), dir.string()};
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  ProtectLicenseLibraries licenses;
  Arena arena;
  testing::internal::CaptureStderr();
  SeparateUnits parsed = ParseSeparateUnits({opts, licenses}, mgr, diag, arena);
  std::string err = testing::internal::GetCapturedStderr();
  EXPECT_FALSE(parsed.read);
  EXPECT_EQ(err, DirectoryReport(dir));
}

TEST(SourceFileOnTheCommandLine, DirectoryStopsAPrecompile) {
  ScratchDir tmp;
  tmp.Write("sources/inner.sv",
            "module inner;\n"
            "endmodule\n");
  auto dir = tmp.dir / "sources";

  CliOptions opts;
  opts.source_files = {dir.string()};
  opts.precompile_library = "L";
  opts.precompile_output = (tmp.dir / "L.dpl").string();
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  testing::internal::CaptureStderr();
  int status = RunPrecompile(opts, mgr, diag);
  std::string err = testing::internal::GetCapturedStderr();
  EXPECT_EQ(status, 1);
  EXPECT_EQ(err, DirectoryReport(dir));
  EXPECT_FALSE(std::filesystem::exists(opts.precompile_output));
}

}  // namespace
