#include <gtest/gtest.h>

#include <filesystem>
#include <string>
#include <vector>

#include "driver/cli_options.h"
#include "fixture_scratch_dir.h"
#include "helpers_command_line.h"

using namespace delta;

namespace {

TEST(SeparateCompilationCommandLine, OptionsFileCarriesAnOptionToItsField) {
  ScratchDir tmp;
  const std::string kOptionsFile =
      tmp.Write("args.f", "--top adder\n").string();

  CliOptions opts;
  EXPECT_TRUE(ParseCommandLine({"-f", kOptionsFile}, opts));
  EXPECT_EQ(opts.top_modules, std::vector<std::string>{"adder"});
}

TEST(SeparateCompilationCommandLine,
     OptionsFileNamingItselfIsRefusedRatherThanRecursed) {
  ScratchDir tmp;
  const std::string kSelfNaming = (tmp.dir / "self.f").string();
  tmp.Write("self.f", "-f " + kSelfNaming + "\n");

  CliOptions opts;
  EXPECT_FALSE(ParseCommandLine({"-f", kSelfNaming}, opts));
}

std::string ParseCapturingStderr(const std::vector<std::string>& args,
                                 CliOptions& opts) {
  std::string err;
  ParseCommandLineCapturingStderr(args, opts, err);
  return err;
}

TEST(SeparateCompilationCommandLine, OptionsFileNamesItselfInAMissingValue) {
  ScratchDir tmp;
  const std::string kOptionsFile =
      tmp.Write("args.f", "--top adder\n--top\n").string();

  CliOptions opts;
  std::string out = ParseCapturingStderr({"-f", kOptionsFile}, opts);
  EXPECT_NE(out.find(kOptionsFile + ":2: --top expects a value"),
            std::string::npos)
      << out;
}

TEST(SeparateCompilationCommandLine, OptionsFileNamesItselfInAnUnknownOption) {
  ScratchDir tmp;
  const std::string kOptionsFile =
      tmp.Write("args.f", "--top adder\n--tpo x\n").string();

  CliOptions opts;
  std::string out = ParseCapturingStderr({"-f", kOptionsFile}, opts);
  EXPECT_NE(out.find(kOptionsFile + ":2: unknown option: --tpo"),
            std::string::npos)
      << out;
}

TEST(SeparateCompilationCommandLine, NestedOptionsFileNamesTheInnerFile) {
  ScratchDir tmp;
  const std::string kInner = tmp.Write("inner.f", "--tpo x\n").string();
  const std::string kOuter =
      tmp.Write("outer.f", "--top adder\n-f " + kInner + "\n").string();

  CliOptions opts;
  std::string out = ParseCapturingStderr({"-f", kOuter}, opts);
  EXPECT_NE(out.find(kInner + ":1: unknown option: --tpo"), std::string::npos)
      << out;
  EXPECT_EQ(out.find(kOuter + ":"), std::string::npos) << out;
}

}  // namespace
