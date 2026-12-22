#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "helpers_held_library.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kChild =
    "module child;\n"
    "endmodule\n";
constexpr const char* kTop =
    "module top;\n"
    "  child c();\n"
    "endmodule\n";
constexpr const char* kSpare =
    "module spare;\n"
    "endmodule\n";
constexpr const char* kConfig =
    "config cfg;\n"
    "  design top;\n"
    "endconfig\n";

constexpr const char* kSpareConfig =
    "config cfg_spare;\n"
    "  design spare;\n"
    "endconfig\n";
constexpr const char* kEmptyConfig =
    "config cfg_empty;\n"
    "  design;\n"
    "endconfig\n";

constexpr const char* kGateTop =
    "module top;\n"
    "endmodule\n";
constexpr const char* kQualifiedConfig =
    "config cfg_gate;\n"
    "  design gateLib.top;\n"
    "endconfig\n";

TEST(ConfigDrivenBinding, ConfigNameAloneDescribesTheWholeDesign) {
  HeldLibrary held;
  held.Hold(kChild, "rtlLib");
  held.Hold(kTop, "rtlLib");
  held.Hold(kSpare, "rtlLib");
  held.Hold(kSpareConfig, "rtlLib");
  held.Hold(kConfig, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.BindConfig("cfg");
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
  EXPECT_TRUE(design->all_modules.contains("child"));
  EXPECT_FALSE(design->all_modules.contains("spare"));
}

TEST(ConfigDrivenBinding, ConfigNamingNoCellDescribesNoDesignToBind) {
  HeldLibrary held;
  held.Hold(kTop, "rtlLib");
  held.Hold(kChild, "rtlLib");
  held.Hold(kEmptyConfig, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.BindConfig("cfg_empty");
  EXPECT_EQ(design, nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "config 'cfg_empty' names no design", 1,
                            "33.4.1.1"));
}

TEST(ConfigDrivenBinding, ConfigNoCompiledFormHoldsIsReported) {
  HeldLibrary held;
  held.Hold(kChild, "rtlLib");
  held.Hold(kTop, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.BindConfig("cfg");
  EXPECT_EQ(design, nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "config 'cfg' was not precompiled", 0, "33.5.4"));
}

TEST(ConfigDrivenBinding, CellTheDesignStatementNamesMustBePrecompiledToo) {
  HeldLibrary held;
  held.Hold(kChild, "rtlLib");
  held.Hold(kConfig, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.BindConfig("cfg");
  EXPECT_EQ(design, nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "cell 'top' was not precompiled", 2, "33.5.3"));
}

TEST(ConfigDrivenBinding, DesignStatementLibraryPicksWhichPrecompiledCell) {
  HeldLibrary held;
  held.Hold(kTop, "rtlLib");
  held.Hold(kGateTop, "gateLib");
  held.Hold(kQualifiedConfig, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.BindConfig("cfg_gate");
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
  EXPECT_EQ(design->top_modules[0]->library, "gateLib");
  EXPECT_TRUE(design->top_modules[0]->children.empty());
}

constexpr const char* kTwoAdderTop =
    "module adder_top;\n"
    "  adder a1();\n"
    "  adder a2();\n"
    "endmodule\n";
constexpr const char* kAdderCell =
    "module adder;\n"
    "endmodule\n";

std::vector<std::string> LibrariesBoundByPrecompiledConfig(
    const std::string& rules, const std::vector<std::string>& order = {}) {
  HeldLibrary rtl;
  HeldLibrary gate;
  rtl.Hold(kTwoAdderTop, "rtlLib");
  rtl.Hold(kAdderCell, "rtlLib");
  gate.Hold(kAdderCell, "gateLib");
  rtl.Hold(
      "config cfg_rules;\n  design rtlLib.adder_top;\n" + rules + "endconfig\n",
      "rtlLib");
  HeldBind h;
  EXPECT_TRUE(h.Load(rtl));
  EXPECT_TRUE(h.Load(gate));
  if (!order.empty()) h.binder.SetLibrarySearchOrder(order);
  auto* design = h.binder.BindConfig("cfg_rules");
  EXPECT_FALSE(h.diag.HasErrors());
  std::vector<std::string> libraries;
  if (design == nullptr || design->top_modules.size() != 1) return libraries;
  for (const auto& child : design->top_modules[0]->children) {
    libraries.emplace_back(child.resolved == nullptr ? std::string_view()
                                                     : child.resolved->library);
  }
  return libraries;
}

TEST(ConfigDrivenBinding, PrecompiledDefaultListNamingGateLibFirstBindsIt) {
  EXPECT_EQ(
      LibrariesBoundByPrecompiledConfig("  default liblist gateLib rtlLib;\n"),
      (std::vector<std::string>{"gateLib", "gateLib"}));
}

TEST(ConfigDrivenBinding, PrecompiledDefaultListNamingRtlLibFirstBindsIt) {
  EXPECT_EQ(
      LibrariesBoundByPrecompiledConfig("  default liblist rtlLib gateLib;\n"),
      (std::vector<std::string>{"rtlLib", "rtlLib"}));
}

TEST(ConfigDrivenBinding, PrecompiledCellClauseOutranksTheDefaultList) {
  EXPECT_EQ(
      LibrariesBoundByPrecompiledConfig("  default liblist rtlLib;\n"
                                        "  cell adder liblist gateLib;\n"),
      (std::vector<std::string>{"gateLib", "gateLib"}));
}

TEST(ConfigDrivenBinding, PrecompiledInstanceClauseRebindsOnlyItsInstance) {
  EXPECT_EQ(LibrariesBoundByPrecompiledConfig(
                "  default liblist rtlLib;\n"
                "  instance adder_top.a2 liblist gateLib;\n"),
            (std::vector<std::string>{"rtlLib", "gateLib"}));
}

TEST(ConfigDrivenBinding, PrecompiledInstanceUseClauseBindsItsInstance) {
  EXPECT_EQ(LibrariesBoundByPrecompiledConfig(
                "  default liblist rtlLib;\n"
                "  instance adder_top.a1 use gateLib.adder;\n"),
            (std::vector<std::string>{"gateLib", "rtlLib"}));
}

TEST(ConfigDrivenBinding, PrecompiledConfigOutranksTheCommandLineSearchOrder) {
  EXPECT_EQ(LibrariesBoundByPrecompiledConfig("  default liblist rtlLib;\n",
                                              {"gateLib", "rtlLib"}),
            (std::vector<std::string>{"rtlLib", "rtlLib"}));
}

TEST(ConfigDrivenBinding, PrecompiledConfigWithNoDefaultOutranksTheOrder) {
  EXPECT_EQ(LibrariesBoundByPrecompiledConfig("", {"gateLib", "rtlLib"}),
            (std::vector<std::string>{"rtlLib", "rtlLib"}));
}

}  // namespace
