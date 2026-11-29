#include <gtest/gtest.h>

#include <iostream>
#include <sstream>
#include <string>

#include "common/types.h"
#include "driver/cli_options.h"
#include "driver/protect_license_libraries.h"
#include "driver/source_units.h"
#include "elaborator/elaborator.h"
#include "fixture_simulator.h"
#include "helpers_include_test_dir.h"
#include "simulator/lowerer.h"
#include "simulator/scheduler.h"

using namespace delta;

namespace {

std::string HeaderLocationAndUserText(const std::string& line) {
  auto open = line.find(" (");
  auto close = line.find("): ");
  if (open == std::string::npos || close == std::string::npos) return line;
  return line.substr(open + 2, close - open - 2) + "|" +
         line.substr(close + 3, line.size() - close - 4);
}

std::string RunFileThroughTheDriver(const std::string& path) {
  CliOptions opts;
  opts.source_files.push_back(path);
  SimFixture f;
  ProtectLicenseLibraries licenses;
  auto pp = PreprocessSources(opts, f.mgr, f.diag, licenses);
  auto* cu = ParseSource(pp, f.mgr, f.diag, f.arena);
  if (cu == nullptr) return "";
  ApplyPreprocMetadata(cu, pp);
  std::ostringstream out;
  std::streambuf* old = std::cout.rdbuf(out.rdbuf());
  Elaborator elab(f.arena, f.diag, cu);
  auto* design = elab.Elaborate("t");
  if (design != nullptr) {
    Lowerer lowerer(f.ctx, f.arena, f.diag);
    lowerer.Lower(design);
    f.scheduler.Run();
  }
  std::cout.rdbuf(old);
  return out.str();
}

TEST(SeveritySystemTaskSim, AMessageAfterALineDirectiveNamesItsFileAndLine) {
  IncludeTestDir tmp;
  auto path =
      tmp.WriteFile("line.sv",
                    "module t;\n"
                    "`line 40 \"renamed.sv\" 0\n"
                    "  initial $info(\"%s:%0d\", `__FILE__, `__LINE__);\n"
                    "endmodule\n");
  std::string out = RunFileThroughTheDriver(path.string());
  EXPECT_EQ(HeaderLocationAndUserText(out), "renamed.sv:40|renamed.sv:40")
      << out;
}

TEST(SeveritySystemTaskSim, AMessageInAnIncludedFileNamesThatFileAndLine) {
  IncludeTestDir tmp;
  auto inc = tmp.WriteFile(
      "sev.svh", "\n  initial $info(\"%s:%0d\", `__FILE__, `__LINE__);\n");
  std::string src = "module t;\n`include \"";
  src += inc.string();
  src += "\"\nendmodule\n";
  auto path = tmp.WriteFile("top.sv", src);
  std::string out = RunFileThroughTheDriver(path.string());
  std::string where = inc.string();
  where += ":2";
  std::string expected = where;
  expected += "|";
  expected += where;
  EXPECT_EQ(HeaderLocationAndUserText(out), expected) << out;
}

}  // namespace
