#include <gtest/gtest.h>

#include "fixture_mapped_unit.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"

using namespace delta;

namespace {

// One unit holds a cell of every kind; a.v holds its first four lines and
// b.vg the rest, so the cell on line 5 opens the second file. The map
// matches neither name as written, only the path the run resolves each to.
TEST(MapCellsByTheirSourceFile, EachCellTakesTheLibraryItsOwnFileMatches) {
  MappedUnit run(
      "library rtlLib rtl/*.v;\n"
      "library gateLib rtl/*.vg;\n");
  ASSERT_TRUE(
      run.Tag("module m; endmodule\n"
              "interface i; endinterface\n"
              "program p; endprogram\n"
              "checker c; endchecker\n"
              "primitive u(output o, input a); table 0 : 1; 1 : 0; endtable "
              "endprimitive\n"
              "package k; endpackage\n"
              "config g; design rtlLib.m; endconfig\n",
              {{1, "a.v"}, {5, "b.vg"}}));
  EXPECT_EQ(run.unit->modules[0]->library, "rtlLib");
  EXPECT_EQ(run.unit->interfaces[0]->library, "rtlLib");
  EXPECT_EQ(run.unit->programs[0]->library, "rtlLib");
  EXPECT_EQ(run.unit->checkers[0]->library, "rtlLib");
  EXPECT_EQ(run.unit->udps[0]->library, "gateLib");
  EXPECT_EQ(run.unit->packages[0]->library, "gateLib");
  EXPECT_EQ(run.unit->configs[0]->library, "gateLib");
}

}  // namespace
