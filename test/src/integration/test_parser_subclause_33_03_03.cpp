#include <gtest/gtest.h>

#include "fixture_library_command_line.h"
#include "fixture_scratch_dir.h"
#include "parser/ast_design.h"

using namespace delta;

namespace {

TEST(MapSourceFilesToLibraries, MapsEveryCellKindEncounteredDuringParsing) {
  ScratchDir tmp;
  auto map_file = tmp.Write("lib.map", "library L *.sv;\n");
  auto src = tmp.Write("all.sv",
                       "module top; endmodule\n"
                       "interface intf; endinterface\n"
                       "program prog; endprogram\n"
                       "checker chk; endchecker\n"
                       "primitive prim(output out, input in);\n"
                       "  table 0 : 0; 1 : 1; endtable\n"
                       "endprimitive\n"
                       "package pkg; endpackage\n"
                       "config cfg; design top; endconfig\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(map_file, {src}));
  ASSERT_EQ(h.unit->modules.size(), 1u);
  ASSERT_EQ(h.unit->interfaces.size(), 1u);
  ASSERT_EQ(h.unit->programs.size(), 1u);
  ASSERT_EQ(h.unit->checkers.size(), 1u);
  ASSERT_EQ(h.unit->udps.size(), 1u);
  ASSERT_EQ(h.unit->packages.size(), 1u);
  ASSERT_EQ(h.unit->configs.size(), 1u);

  EXPECT_EQ(h.unit->modules[0]->library, "L");
  EXPECT_EQ(h.unit->interfaces[0]->library, "L");
  EXPECT_EQ(h.unit->programs[0]->library, "L");
  EXPECT_EQ(h.unit->checkers[0]->library, "L");
  EXPECT_EQ(h.unit->udps[0]->library, "L");
  EXPECT_EQ(h.unit->packages[0]->library, "L");
  EXPECT_EQ(h.unit->configs[0]->library, "L");
}

TEST(MapSourceFilesToLibraries, MapsCellUsingDeclarationFromIncludedMapFile) {
  ScratchDir tmp;
  tmp.Write("sub.map", "library subLib *.sv;\n");
  auto top = tmp.Write("top.map",
                       "library topLib *.v;\n"
                       "include sub.map;\n");
  auto src = tmp.Write("dut.sv", "module dut; endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(top, {src}));
  ASSERT_EQ(h.unit->modules.size(), 1u);
  EXPECT_EQ(h.unit->modules[0]->library, "subLib");
}

TEST(MapSourceFilesToLibraries,
     MapsCellUsingDeclarationFromSeparatelyLoadedMapFile) {
  ScratchDir tmp;
  auto first = tmp.Write("a/lib.map", "library alpha *.v;\n");
  auto second = tmp.Write("b/lib.map", "library beta *.sv;\n");
  auto src = tmp.Write("b/dut.sv", "module dut; endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.LoadMap(first));
  ASSERT_TRUE(h.LoadMap(second));
  ASSERT_TRUE(h.Compile({src}));
  ASSERT_EQ(h.unit->modules.size(), 1u);
  EXPECT_EQ(h.unit->modules[0]->library, "beta");
}

TEST(MapSourceFilesToLibraries, MapsEachSourceFileByItsOwnName) {
  ScratchDir tmp;
  auto map_file = tmp.Write("lib.map",
                            "library rtl *.v;\n"
                            "library gates *.vg;\n");
  auto rtl_src = tmp.Write("top.v", "module top; endmodule\n");
  auto gate_src = tmp.Write("top.vg", "module top; endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(map_file, {rtl_src, gate_src}));
  ASSERT_EQ(h.unit->modules.size(), 2u);
  EXPECT_EQ(h.unit->modules[0]->library, "rtl");
  EXPECT_EQ(h.unit->modules[1]->library, "gates");
}

}  // namespace
