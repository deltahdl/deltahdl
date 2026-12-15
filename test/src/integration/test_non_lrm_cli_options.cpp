#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "driver/cli_options.h"
#include "fixture_scratch_dir.h"
#include "helpers_command_line.h"

using namespace delta;

namespace {

TEST(OptionsFile, FileThatCannotBeOpenedStopsTheParse) {
  ScratchDir tmp;
  const std::string kAbsent = (tmp.dir / "absent.f").string();

  CliOptions opts;
  std::string err;
  EXPECT_FALSE(
      ParseCommandLineCapturingStderr({"-f", kAbsent, "m.sv"}, opts, err));
  EXPECT_NE(err.find("cannot open options file '" + kAbsent + "'"),
            std::string::npos)
      << err;
  EXPECT_TRUE(opts.source_files.empty());
}

TEST(OptionsFile, FileThatCannotBeReadStopsTheParse) {
  ScratchDir tmp;
  const std::string kFolder = tmp.dir.string();

  CliOptions opts;
  std::string err;
  EXPECT_FALSE(
      ParseCommandLineCapturingStderr({"-f", kFolder, "m.sv"}, opts, err));
  EXPECT_EQ(err, "error: cannot read options file '" + kFolder +
                     "': Is a directory\n");
  EXPECT_TRUE(opts.source_files.empty());
}

TEST(OptionsFile, HashWordCommentsOutTheRestOfItsLine) {
  ScratchDir tmp;
  const std::string kOptionsFile =
      tmp.Write("args.f", "--top adder #--seed 9\n--seed 7 a#b.sv\n").string();

  CliOptions opts;
  EXPECT_TRUE(ParseCommandLine({"-f", kOptionsFile}, opts));
  EXPECT_EQ(opts.top_modules, std::vector<std::string>{"adder"});
  EXPECT_EQ(opts.seed, 7U);
  EXPECT_EQ(opts.source_files, std::vector<std::string>{"a#b.sv"});
}

}  // namespace
