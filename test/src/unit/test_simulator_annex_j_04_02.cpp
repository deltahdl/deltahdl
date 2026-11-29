#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "driver/cli_options.h"
#include "helpers_command_line.h"
#include "simulator/foreign_code.h"

using namespace delta;

namespace {

TEST(ForeignCodeExamples, ABootstrapFileBeforeAnySvRootResolvesAtTheCwd) {
  CliOptions opts;
  ASSERT_TRUE(
      ParseCommandLine({"-sv_liblist", "boot", "-sv_root", "/late"}, opts));
  const std::string kCwd = ForeignCodeLocator().Root();
  ASSERT_EQ(opts.sv_liblists.size(), 1u);
  EXPECT_EQ(opts.sv_liblists[0].path, kCwd + "/boot");
  EXPECT_EQ(opts.sv_liblists[0].root, kCwd);
  const ForeignCodeBootstrap kBootstrap =
      ParseForeignCodeBootstrap("#!SV_LIBRARIES\n lib\n");
  ASSERT_TRUE(kBootstrap.Ok());
  EXPECT_EQ(
      ForeignCodeResolveBootstrapEntries(kBootstrap, opts.sv_liblists[0].root),
      std::vector<std::string>{kCwd + "/lib"});
  EXPECT_EQ(ForeignCodeResolveBootstrapEntries(kBootstrap, ""),
            std::vector<std::string>{kCwd + "/lib"});
}

}  // namespace
