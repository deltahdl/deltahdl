#include <gtest/gtest.h>

#include "parser/precompiled_library.h"

using namespace delta;
namespace {

TEST(SeparateCompilationTool, CellNamesListsTheDefinitions) {
  auto names = PrecompiledLibrary::CellNames(
      "module adder; endmodule\n"
      "interface bus; endinterface\n"
      "package p; endpackage\n"
      "module top; endmodule\n");
  ASSERT_EQ(names.size(), 3u);
  EXPECT_EQ(names[0], "adder");
  EXPECT_EQ(names[1], "top");
  EXPECT_EQ(names[2], "bus");
}

}  // namespace
