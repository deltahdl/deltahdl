#include <gtest/gtest.h>

#include <string_view>
#include <vector>

#include "elaborator/elaborator.h"
#include "fixture_library_command_line.h"
#include "fixture_scratch_dir.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

using Libraries = std::vector<std::string_view>;

constexpr const char* kAdder =
    "module adder;\n"
    "endmodule\n";

constexpr const char* kTop =
    "module top;\n"
    "  adder a1();\n"
    "endmodule\n";

TEST(ModuleNameAcrossLibraries, OneNameInTwoLibrariesKeepsBothWithoutWarning) {
  ScratchDir tmp;
  tmp.Write("lib.map",
            "library rtlLib rtl/*.v;\n"
            "library gateLib gate/*.vg;\n");
  auto top = tmp.Write("rtl/top.v", kTop);
  auto rtl = tmp.Write("rtl/adder.v", kAdder);
  auto gate = tmp.Write("gate/adder.vg", kAdder);

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {top, rtl, gate}));
  Elaborator elab(h.arena, h.diag, h.unit);
  ASSERT_NE(elab.Elaborate("top"), nullptr);
  EXPECT_FALSE(h.diag.HasErrors());
  EXPECT_EQ(WarningCount(h.diag), 0u);
  EXPECT_EQ(h.LibrariesOf("adder"), (Libraries{"rtlLib", "gateLib"}));
}

TEST(ModuleNameAcrossLibraries, OneNameTwiceInOneLibraryWarnsAndKeepsOne) {
  ScratchDir tmp;
  tmp.Write("lib.map",
            "library rtlLib rtl/*.v;\n"
            "library gateLib gate/*.vg;\n");
  auto top = tmp.Write("rtl/top.v", kTop);
  auto rtl = tmp.Write("rtl/adder.v", kAdder);
  auto again = tmp.Write("rtl/adder_again.v",
                         "// The second adder of rtlLib follows this line.\n"
                         "module adder;\n"
                         "endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {top, rtl, again}));
  Elaborator elab(h.arena, h.diag, h.unit);
  ASSERT_NE(elab.Elaborate("top"), nullptr);
  EXPECT_FALSE(h.diag.HasErrors());
  EXPECT_TRUE(ReportedWarning(h.Reports(),
                              "module 'adder' is written to library 'rtlLib' "
                              "more than once in this invocation",
                              2, "33.3.1.1"));
  EXPECT_EQ(h.LibrariesOf("adder"), Libraries{"rtlLib"});
}

}  // namespace
