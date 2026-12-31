#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "driver/cli_options.h"
#include "fixture_mapped_unit.h"
#include "helpers_command_line.h"
#include "parser/library_map.h"

using namespace delta;
namespace {

TEST(CommandLineLibrarySearchOrder, NoEntryButALibraryNameEntersTheOrder) {
  std::vector<std::string> entries;
  entries.push_back("/proj/lib1/*.v");
  entries.push_back("*.v");
  entries.push_back("2lib");
  entries.push_back("");
  entries.push_back("a-lib");

  LibraryMap map;
  std::vector<std::string> errors;
  auto order = map.ResolveSearchOrder(entries, &errors);
  EXPECT_TRUE(order.empty());
  EXPECT_EQ(errors.size(), entries.size());
}

using Order = std::vector<std::string>;

constexpr const char* kThreeLibraries =
    "library rtlLib *.v;\n"
    "library aLib *.va;\n"
    "library rtlLib *.vh;\n"
    "library gateLib *.vg;\n";

TEST(CommandLineLibrarySearchOrder, NoOrderGivenLeavesTheOrderOfDeclaration) {
  const MappedUnit kRun(kThreeLibraries);
  EXPECT_EQ(kRun.map.ResolveSearchOrder({}),
            (Order{"rtlLib", "aLib", "gateLib"}));
}

TEST(CommandLineLibrarySearchOrder, AnOrderGivenComesBeforeTheDeclaredOne) {
  const MappedUnit kRun(kThreeLibraries);
  std::vector<std::string> errors;
  EXPECT_EQ(
      kRun.map.ResolveSearchOrder({"gateLib", "aLib", "gateLib"}, &errors),
      (Order{"gateLib", "aLib", "rtlLib"}));
  EXPECT_TRUE(errors.empty());
}

TEST(CommandLineLibrarySearchOrder, EverySimpleIdentifierIsALibraryName) {
  const Order kNames = {"_lib", "Zlib$2", "zA9_0"};
  std::vector<std::string> errors;
  EXPECT_EQ(LibraryMap().ResolveSearchOrder(kNames, &errors), kNames);
  EXPECT_TRUE(errors.empty());
}

TEST(CommandLineLibrarySearchOrder, AnEntryHoldingAnotherCharacterIsRefused) {
  const Order kEntries = {"{lib", "[lib", "@lib", "`lib", "a{b",
                          "a[b",  "a:b",  "a/b",  "a@b",  "a`b"};
  std::vector<std::string> errors;
  EXPECT_TRUE(LibraryMap().ResolveSearchOrder(kEntries, &errors).empty());
  ASSERT_EQ(errors.size(), kEntries.size());
  EXPECT_EQ(errors[6],
            "library search order entry 'a:b' is not a library name");
  EXPECT_TRUE(LibraryMap().ResolveSearchOrder(kEntries).empty());
}

TEST(CommandLineLibrarySearchOrder, EachNameOnTheCommandLineJoinsTheOrder) {
  CliOptions opts;
  EXPECT_TRUE(
      ParseCommandLine({"-L", "gateLib", "adder.v", "-L", "aLib"}, opts));
  EXPECT_EQ(opts.source_files, std::vector<std::string>{"adder.v"});
  const MappedUnit kRun(kThreeLibraries);
  std::vector<std::string> errors;
  EXPECT_EQ(kRun.map.ResolveSearchOrder(opts.lib_search_order, &errors),
            (Order{"gateLib", "aLib", "rtlLib"}));
  EXPECT_TRUE(errors.empty());
}

TEST(CommandLineLibrarySearchOrder, AnOptionWithNoNameBehindItIsRejected) {
  CliOptions opts;
  std::string err;
  EXPECT_FALSE(ParseCommandLineCapturingStderr({"adder.v", "-L"}, opts, err));
  EXPECT_EQ(err, "-L expects a value\n");
  EXPECT_TRUE(opts.lib_search_order.empty());
}

}  // namespace
