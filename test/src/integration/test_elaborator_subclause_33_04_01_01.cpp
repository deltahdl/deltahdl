#include <gtest/gtest.h>

#include "fixture_config_unit.h"
#include "fixture_scratch_dir.h"
#include "parser/library_map.h"

using namespace delta;
namespace {

TEST(ConfigDesignStatement, OmittedLibraryDefaultsToConfigLibrary) {
  ScratchDir tmp;
  MappedConfigUnit u;
  ASSERT_TRUE(u.ParseUnderMap(tmp, "library myLib *.v;\n",
                              "module top; endmodule\n"
                              "config c;\n"
                              "  design top;\n"
                              "endconfig\n"));
  ASSERT_EQ(u.ConfigLibrary(), "myLib");
  u.ElaborateTop("top");
  EXPECT_FALSE(u.diag.HasErrors());

  ASSERT_EQ(u.cu->configs[0]->design_cells.size(), 1u);
  EXPECT_EQ(u.cu->configs[0]->design_cells[0].library, "myLib");
  EXPECT_EQ(u.cu->configs[0]->design_cells[0].cell, "top");
}

TEST(ConfigDesignStatement, ExplicitLibraryIsNotOverridden) {
  ScratchDir tmp;
  MappedConfigUnit u;
  ASSERT_TRUE(u.ParseUnderMap(tmp, "library otherLib *.v;\n",
                              "module top; endmodule\n"
                              "config c;\n"
                              "  design work.top;\n"
                              "endconfig\n"));
  ASSERT_EQ(u.ConfigLibrary(), "otherLib");
  u.ElaborateTop("top");
  EXPECT_FALSE(u.diag.HasErrors());

  ASSERT_EQ(u.cu->configs[0]->design_cells.size(), 1u);
  EXPECT_EQ(u.cu->configs[0]->design_cells[0].library, "work");
  EXPECT_EQ(u.cu->configs[0]->design_cells[0].cell, "top");
}

TEST(ConfigDesignStatement, MixedOmittedAndExplicitLibrariesResolvedPerCell) {
  ScratchDir tmp;
  MappedConfigUnit u;
  ASSERT_TRUE(u.ParseUnderMap(tmp, "library myLib *.v;\n",
                              "module c; endmodule\n"
                              "module d; endmodule\n"
                              "config cfg;\n"
                              "  design c work.d;\n"
                              "endconfig\n"));
  ASSERT_EQ(u.ConfigLibrary(), "myLib");
  u.ElaborateTop("c");
  EXPECT_FALSE(u.diag.HasErrors());

  ASSERT_EQ(u.cu->configs[0]->design_cells.size(), 2u);
  EXPECT_EQ(u.cu->configs[0]->design_cells[0].library, "myLib");
  EXPECT_EQ(u.cu->configs[0]->design_cells[0].cell, "c");
  EXPECT_EQ(u.cu->configs[0]->design_cells[1].library, "work");
  EXPECT_EQ(u.cu->configs[0]->design_cells[1].cell, "d");
}

}  // namespace
