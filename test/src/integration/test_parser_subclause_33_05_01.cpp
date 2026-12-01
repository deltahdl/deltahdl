#include <gtest/gtest.h>

#include <string_view>
#include <vector>

#include "fixture_library_command_line.h"
#include "fixture_scratch_dir.h"
#include "helpers_reported_error.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"

using namespace delta;

namespace {

using Libraries = std::vector<std::string_view>;

TEST(LibraryCommandLineCompile,
     CellNoInstanceNamesIsStillMappedIntoItsLibrary) {
  ScratchDir tmp;
  tmp.Write("lib.map",
            "library rtlLib rtl/*.v;\n"
            "library gateLib gate/*.vg;\n");
  auto top = tmp.Write("rtl/top.v",
                       "module top;\n"
                       "  adder a1();\n"
                       "endmodule\n");
  auto gate = tmp.Write("gate/adder.vg",
                        "module adder;\n"
                        "endmodule\n"
                        "module spare_adder;\n"
                        "endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {top, gate}));

  EXPECT_EQ(h.LibrariesOf("spare_adder"), Libraries{"gateLib"});
  EXPECT_EQ(h.LibrariesOf("adder"), Libraries{"gateLib"});
  EXPECT_EQ(h.LibrariesOf("top"), Libraries{"rtlLib"});
}

TEST(LibraryCommandLineCompile, CompiledCellsAccumulateIntoOneCompilationUnit) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library rtlLib src/*.v;\n");
  auto one = tmp.Write("src/one.v",
                       "module one;\n"
                       "endmodule\n");
  auto two = tmp.Write("src/two.v",
                       "module two;\n"
                       "endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {one, two}));

  ASSERT_EQ(h.unit->modules.size(), 2u);
  EXPECT_EQ(h.unit->modules[0]->name, "one");
  EXPECT_EQ(h.unit->modules[1]->name, "two");
  EXPECT_EQ(h.unit->modules[0]->library, "rtlLib");
  EXPECT_EQ(h.unit->modules[1]->library, "rtlLib");
}

TEST(LibraryCommandLineCompile,
     NonModuleCellsKeepToTheirOwnDescriptionsLibrary) {
  ScratchDir tmp;
  tmp.Write("lib.map",
            "library alphaLib alpha/*.sv;\n"
            "library betaLib beta/*.sv;\n");
  auto a = tmp.Write("alpha/a.sv",
                     "module ma;\n"
                     "endmodule\n"
                     "interface iface;\n"
                     "endinterface\n"
                     "program prog;\n"
                     "endprogram\n"
                     "primitive prim(output o, input a);\n"
                     "  table\n"
                     "    0 : 0;\n"
                     "    1 : 1;\n"
                     "  endtable\n"
                     "endprimitive\n"
                     "package pkg;\n"
                     "endpackage\n"
                     "config cfg;\n"
                     "  design ma;\n"
                     "endconfig\n");
  auto b = tmp.Write("beta/b.sv",
                     "module mb;\n"
                     "endmodule\n"
                     "interface iface;\n"
                     "endinterface\n"
                     "program prog;\n"
                     "endprogram\n"
                     "primitive prim(output o, input a);\n"
                     "  table\n"
                     "    0 : 1;\n"
                     "    1 : 0;\n"
                     "  endtable\n"
                     "endprimitive\n"
                     "package pkg;\n"
                     "endpackage\n"
                     "config cfg;\n"
                     "  design mb;\n"
                     "endconfig\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {a, b}));

  const Libraries kBoth{"alphaLib", "betaLib"};
  EXPECT_EQ(h.LibrariesOf("iface"), kBoth);
  EXPECT_EQ(h.LibrariesOf("prog"), kBoth);
  EXPECT_EQ(h.LibrariesOf("prim"), kBoth);
  EXPECT_EQ(h.LibrariesOf("pkg"), kBoth);
  EXPECT_EQ(h.LibrariesOf("cfg"), kBoth);
}

TEST(LibraryCommandLineCompile,
     DescriptionNoLibraryDeclarationClaimsStillCompiles) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library rtlLib rtl/*.v;\n");
  auto loose = tmp.Write("other/loose.v",
                         "module loose;\n"
                         "endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {loose}));

  EXPECT_EQ(h.LibrariesOf("loose"), Libraries{"work"});
}

TEST(LibraryCommandLineCompile, DescriptionLeftOffTheCommandLineIsNotRead) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library rtlLib src/*.v;\n");
  auto named = tmp.Write("src/named.v",
                         "module named;\n"
                         "endmodule\n");
  tmp.Write("src/unnamed.v",
            "module unnamed;\n"
            "endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {named}));

  EXPECT_EQ(h.LibrariesOf("named"), Libraries{"rtlLib"});
  EXPECT_TRUE(h.LibrariesOf("unnamed").empty());
}

TEST(LibraryCommandLineCompile,
     UnparseableDescriptionIsReportedAsASyntaxError) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library rtlLib src/*.v;\n");
  auto bad = tmp.Write("src/bad.v",
                       "module bad;\n"
                       "  this is not legal SystemVerilog\n");

  LibraryCommandLine h;
  EXPECT_FALSE(h.CompileUnderMap(tmp.dir / "lib.map", {bad}));
  EXPECT_TRUE(ReportedError(h.Reports(), "unexpected token in module body", 2,
                            "23.2.4"));
}

TEST(LibraryCommandLineCompile,
     DescriptionClaimedByTwoLibrariesNamesBothInItsDiagnostic) {
  ScratchDir tmp;
  tmp.Write("lib.map",
            "library alphaLib src/cell.v;\n"
            "library betaLib src/cell.v;\n");
  auto src = tmp.Write("src/cell.v",
                       "module one_cell;\n"
                       "endmodule\n");

  LibraryCommandLine h;
  EXPECT_FALSE(h.CompileUnderMap(tmp.dir / "lib.map", {src}));
  ASSERT_EQ(h.diag.Diagnostics().size(), 1u);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "source description claimed by more than one "
                            "library (alphaLib, betaLib): " +
                                src.string(),
                            1, "33.3.1.1"));
}

TEST(LibraryCommandLineCompile,
     CheckerIsWrittenIntoTheLibraryItsDescriptionMapsTo) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library chkLib checked/*.sv;\n");
  auto src = tmp.Write("checked/chk.sv",
                       "checker watchdog;\n"
                       "endchecker\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {src}));
  EXPECT_EQ(h.LibrariesOf("watchdog"), Libraries{"chkLib"});
}

TEST(LibraryCommandLineCompile, EveryDesignElementKindIsWrittenIntoTheLibrary) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library everyLib every/*.sv;\n");
  auto src = tmp.Write("every/all_kinds.sv",
                       "module top_cell;\n"
                       "endmodule\n"
                       "program test_prog;\n"
                       "endprogram\n"
                       "interface bus_if;\n"
                       "endinterface\n"
                       "checker watchdog;\n"
                       "endchecker\n"
                       "package util_pkg;\n"
                       "endpackage\n"
                       "primitive inv_prim(output o, input a);\n"
                       "  table\n"
                       "    0 : 1;\n"
                       "    1 : 0;\n"
                       "  endtable\n"
                       "endprimitive\n"
                       "config cfg_all;\n"
                       "  design top_cell;\n"
                       "endconfig\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {src}));
  const Libraries kEvery{"everyLib"};
  EXPECT_EQ(h.LibrariesOf("top_cell"), kEvery);
  EXPECT_EQ(h.LibrariesOf("test_prog"), kEvery);
  EXPECT_EQ(h.LibrariesOf("bus_if"), kEvery);
  EXPECT_EQ(h.LibrariesOf("watchdog"), kEvery);
  EXPECT_EQ(h.LibrariesOf("util_pkg"), kEvery);
  EXPECT_EQ(h.LibrariesOf("inv_prim"), kEvery);
  EXPECT_EQ(h.LibrariesOf("cfg_all"), kEvery);
}

}  // namespace
