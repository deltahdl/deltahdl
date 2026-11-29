#include <gtest/gtest.h>

#include <string>
#include <vector>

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

}  // namespace
