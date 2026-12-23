#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_config_unit.h"
#include "fixture_diagnosed.h"
#include "helpers_diagnostic_view.h"
#include "helpers_held_library.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

bool ReportsACellNotPrecompiled(const DiagnosticView& diags) {
  return FindMessage(diags, "was not precompiled") != nullptr;
}

constexpr const char* kLeaf =
    "module leaf;\n"
    "endmodule\n";
constexpr const char* kMid =
    "module mid;\n"
    "  leaf l();\n"
    "endmodule\n";
constexpr const char* kTop =
    "module top;\n"
    "  mid m();\n"
    "endmodule\n";

constexpr const char* kOther =
    "module other;\n"
    "  leaf l();\n"
    "endmodule\n";
constexpr const char* kSpare =
    "module spare;\n"
    "endmodule\n";

constexpr const char* kTwice =
    "module twice;\n"
    "  leaf l1();\n"
    "  leaf l2();\n"
    "endmodule\n";

constexpr const char* kAdder =
    "module adder;\n"
    "endmodule\n";
constexpr const char* kAdderTop =
    "module adder_top;\n"
    "  adder a1();\n"
    "endmodule\n";

constexpr const char* kTwoMissing =
    "module two_missing;\n"
    "  gone_a a1();\n"
    "  gone_b b1();\n"
    "endmodule\n";

constexpr const char* kMissingBelowAnother =
    "module missing_below_another;\n"
    "\n"
    "  leaf l();\n"
    "  gone g();\n"
    "endmodule\n";

constexpr const char* kGenerateTop =
    "module generate_top;\n"
    "  if (1) begin : g\n"
    "    leaf l();\n"
    "  end\n"
    "endmodule\n";

constexpr const char* kDeclaresItsChild =
    "module declares_its_child;\n"
    "  module inner;\n"
    "  endmodule\n"
    "  inner i();\n"
    "endmodule\n";

constexpr const char* kInterface =
    "interface ifc;\n"
    "endinterface\n";
constexpr const char* kHoldsInterface =
    "module holds_interface;\n"
    "  ifc i();\n"
    "endmodule\n";

constexpr const char* kPrimitive =
    "primitive ubuf(output o, input i);\n"
    "  table\n"
    "    0 : 0;\n"
    "    1 : 1;\n"
    "  endtable\n"
    "endprimitive\n";
constexpr const char* kHoldsPrimitive =
    "module holds_primitive;\n"
    "  wire y;\n"
    "  wire a;\n"
    "  ubuf u1(y, a);\n"
    "endmodule\n";

TEST(SeparateCompilationBinding, TopIsBoundFromNothingButItsName) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kMid, "rtlLib");
  held.Hold(kTop, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.Bind({"top"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
}

TEST(SeparateCompilationBinding, TopNamedAsLibCellIsBoundFromThatLibrary) {
  HeldLibrary rtl;
  HeldLibrary gate;
  rtl.Hold("module adder;\nendmodule\n", "rtlLib");
  gate.Hold("module adder;\nendmodule\n", "gateLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(rtl));
  ASSERT_TRUE(h.Load(gate));
  auto* design = h.binder.Bind({"gateLib.adder"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->library, "gateLib");
}

TEST(SeparateCompilationBinding, ConfigNamedAsLibCellIsTakenFromThatLibrary) {
  HeldLibrary rtl;
  HeldLibrary gate;
  rtl.Hold(
      "module top;\nendmodule\n"
      "config cfg;\n  design rtlLib.top;\nendconfig\n",
      "rtlLib");
  gate.Hold(
      "module other;\nendmodule\n"
      "config cfg;\n  design gateLib.other;\nendconfig\n",
      "gateLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(rtl));
  ASSERT_TRUE(h.Load(gate));
  auto* design = h.binder.BindConfig("gateLib.cfg");
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "other");
}

TEST(SeparateCompilationBinding, EveryNamedTopRootsTheBoundDesign) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kMid, "rtlLib");
  held.Hold(kTop, "rtlLib");
  held.Hold(kOther, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.Bind({"top", "other"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 2u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
  EXPECT_EQ(design->top_modules[1]->name, "other");
}

TEST(SeparateCompilationBinding, ATopNamedTwiceRootsOneHierarchy) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kMid, "rtlLib");
  held.Hold(kTop, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.Bind({"top", "top"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
}

TEST(SeparateCompilationBinding, NamingNoTopAtAllIsReported) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kMid, "rtlLib");
  held.Hold(kTop, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.Bind({}), nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "no top-level module was named to elaborate", 0,
                            ""));
}

TEST(SeparateCompilationBinding, SubinstancesComeOutOfThePrecompiledForm) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kMid, "rtlLib");
  held.Hold(kTop, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.Bind({"top"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(design->all_modules.size(), 3u);
  EXPECT_TRUE(design->all_modules.contains("top"));
  EXPECT_TRUE(design->all_modules.contains("mid"));
  EXPECT_TRUE(design->all_modules.contains("leaf"));
}

TEST(SeparateCompilationBinding, EachInstanceMetIsBoundToItsPrecompiledCell) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kTwice, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.Bind({"twice"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  ASSERT_EQ(design->top_modules[0]->children.size(), 2u);
  EXPECT_EQ(design->top_modules[0]->children[0].inst_name, "l1");
  EXPECT_NE(design->top_modules[0]->children[0].resolved, nullptr);
  EXPECT_EQ(design->top_modules[0]->children[1].inst_name, "l2");
  EXPECT_NE(design->top_modules[0]->children[1].resolved, nullptr);
}

TEST(SeparateCompilationBinding, CellInAGenerateIsBoundAsItIsLocated) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kGenerateTop, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.Bind({"generate_top"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->all_modules.contains("leaf"));
}

TEST(SeparateCompilationBinding, CellNoNamedTopReachesIsNotBound) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kMid, "rtlLib");
  held.Hold(kTop, "rtlLib");
  held.Hold(kSpare, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  auto* design = h.binder.Bind({"top"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_FALSE(design->all_modules.contains("spare"));
}

TEST(SeparateCompilationBinding, DescentCrossesFromOneCompiledFormToAnother) {
  HeldLibrary rtl;
  HeldLibrary gate;
  gate.Hold(kAdder, "gateLib");
  rtl.Hold(kAdderTop, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(rtl));
  ASSERT_TRUE(h.Load(gate));
  auto* design = h.binder.Bind({"adder_top"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_TRUE(design->all_modules.contains("adder"));
  EXPECT_EQ(design->all_modules.at("adder")->library, "gateLib");
}

TEST(SeparateCompilationBinding, CellBelowATopNeverCompiledStopsTheBind) {
  HeldLibrary held;
  held.Hold(kMid, "rtlLib");
  held.Hold(kTop, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.Bind({"top"}), nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "cell 'leaf' was not precompiled", 2, "33.5.3"));
}

TEST(SeparateCompilationBinding, TwoCellsMissingUnderOneTopAreBothNamed) {
  HeldLibrary held;
  held.Hold(kTwoMissing, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.Bind({"two_missing"}), nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "cell 'gone_a' was not precompiled", 2, "33.5.3"));
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "cell 'gone_b' was not precompiled", 3, "33.5.3"));
}

TEST(SeparateCompilationBinding, CellInAGenerateIsCheckedBeforeBinding) {
  HeldLibrary held;
  held.Hold(kGenerateTop, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.Bind({"generate_top"}), nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "cell 'leaf' was not precompiled", 3, "33.5.3"));
}

TEST(SeparateCompilationBinding, CellDeclaredInsideItsParentNeedsNoLibrary) {
  HeldLibrary held;
  held.Hold(kDeclaresItsChild, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  h.binder.Bind({"declares_its_child"});
  EXPECT_FALSE(ReportsACellNotPrecompiled(h.diag));
}

TEST(SeparateCompilationBinding, InterfaceHeldInALibraryCountsAsPrecompiled) {
  HeldLibrary held;
  held.Hold(kInterface, "rtlLib");
  held.Hold(kHoldsInterface, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  h.binder.Bind({"holds_interface"});
  EXPECT_FALSE(ReportsACellNotPrecompiled(h.diag));
}

TEST(SeparateCompilationBinding, TopNamedButNeverCompiledIsReportedByName) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.Bind({"top"}), nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "cell 'top' was not precompiled", 0, "33.5.3"));
}

TEST(SeparateCompilationBinding, PrimitiveHeldInALibraryCountsAsPrecompiled) {
  HeldLibrary held;
  held.Hold(kPrimitive, "rtlLib");
  held.Hold(kHoldsPrimitive, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  h.binder.Bind({"holds_primitive"});
  EXPECT_FALSE(ReportsACellNotPrecompiled(h.diag));
}

TEST(SeparateCompilationBinding, OneCompiledFormServesBindAfterBind) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kMid, "rtlLib");
  held.Hold(kTop, "rtlLib");

  HeldBind first;
  ASSERT_TRUE(first.Load(held));
  ASSERT_NE(first.binder.Bind({"top"}), nullptr);

  HeldBind second;
  ASSERT_TRUE(second.Load(held));
  auto* design = second.binder.Bind({"top"});
  ASSERT_FALSE(second.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(design->all_modules.size(), 3u);
}

TEST(SeparateCompilationBinding, LoadingAFileThatIsNoCompiledFormIsReported) {
  HeldBind h;
  EXPECT_FALSE(h.Load(std::string("this file was written by someone else")));
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "no cells read from library 'held.dpl'", 0, ""));
}

TEST(SeparateCompilationBinding, CellNotPrecompiledNames33_5_3) {
  HeldLibrary held;
  held.Hold(kTwoMissing, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.Bind({"two_missing"}), nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "cell 'gone_a' was not precompiled", 2, "33.5.3"));
}

TEST(SeparateCompilationBinding, CellNotPrecompiledStandsAtItsInstantiation) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kMissingBelowAnother, "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.Bind({"missing_below_another"}), nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "cell 'gone' was not precompiled", 4, "33.5.3"));
}

constexpr const char* kLeafBesideACuTypedef =
    "typedef logic [7:0] byte_t;\n"
    "module leaf;\n"
    "endmodule\n";

TEST(SeparateCompilationBinding,
     CompilationUnitDeclarationDoesNotCrossAPrecompiledRecord) {
  HeldLibrary held;
  held.Hold(kLeafBesideACuTypedef, "rtlLib");

  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.target.modules.size(), 1u);
  EXPECT_EQ(cells.target.modules[0]->name, "leaf");
  EXPECT_TRUE(cells.target.cu_items.empty());
}

constexpr const char* kAdderUser =
    "module user;\n"
    "  adder a1();\n"
    "endmodule\n";

std::string BoundAdderLibrary(const std::vector<std::string>& order) {
  HeldLibrary rtl;
  HeldLibrary gate;
  rtl.Hold(kAdderUser, "rtlLib");
  rtl.Hold(kAdder, "rtlLib");
  gate.Hold(kAdder, "gateLib");

  HeldBind h;
  EXPECT_TRUE(h.Load(rtl));
  EXPECT_TRUE(h.Load(gate));
  h.binder.SetLibrarySearchOrder(order);
  auto* design = h.binder.Bind({"user"});
  EXPECT_FALSE(h.diag.HasErrors());
  if (design == nullptr || design->top_modules.size() != 1 ||
      design->top_modules[0]->children.size() != 1 ||
      design->top_modules[0]->children[0].resolved == nullptr) {
    return "";
  }
  return std::string(design->top_modules[0]->children[0].resolved->library);
}

TEST(SeparateCompilationBinding, SearchOrderNamingGateLibFirstBindsItsAdder) {
  EXPECT_EQ(BoundAdderLibrary({"gateLib", "rtlLib"}), "gateLib");
}

TEST(SeparateCompilationBinding, SearchOrderNamingRtlLibFirstBindsItsAdder) {
  EXPECT_EQ(BoundAdderLibrary({"rtlLib", "gateLib"}), "rtlLib");
}

bool BindsWithItsCellPrecompiled(const char* cell, const char* holder,
                                 const char* top, std::string_view bound) {
  HeldLibrary held;
  held.Hold(cell, "rtlLib");
  held.Hold(holder, "rtlLib");
  HeldBind h;
  EXPECT_TRUE(h.Load(held));
  auto* design = h.binder.Bind({top});
  if (design == nullptr || h.diag.HasErrors()) return false;
  return bound.empty() || design->all_modules.contains(bound);
}

HandedOverDiagnostics BindWithItsCellMissing(const char* holder,
                                             const char* top) {
  HeldLibrary held;
  held.Hold(holder, "rtlLib");
  HeldBind h;
  EXPECT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.Bind({top}), nullptr);
  return {h.diag, holder};
}

TEST(SeparateCompilationBinding, InterfaceNeverCompiledStopsTheBind) {
  EXPECT_TRUE(
      ReportedError(BindWithItsCellMissing(kHoldsInterface, "holds_interface"),
                    "cell 'ifc' was not precompiled", 2, "33.5.3"));
}

TEST(SeparateCompilationBinding, PrimitiveNeverCompiledStopsTheBind) {
  EXPECT_TRUE(
      ReportedError(BindWithItsCellMissing(kHoldsPrimitive, "holds_primitive"),
                    "cell 'ubuf' was not precompiled", 4, "33.5.3"));
}

constexpr const char* kProgram =
    "program pgm;\n"
    "endprogram\n";
constexpr const char* kHoldsProgram =
    "module holds_program;\n"
    "  pgm p();\n"
    "endmodule\n";

TEST(SeparateCompilationBinding, ProgramNeverCompiledStopsTheBind) {
  EXPECT_TRUE(
      ReportedError(BindWithItsCellMissing(kHoldsProgram, "holds_program"),
                    "cell 'pgm' was not precompiled", 2, "33.5.3"));
}

TEST(SeparateCompilationBinding, ProgramHeldInALibraryCountsAsPrecompiled) {
  EXPECT_TRUE(BindsWithItsCellPrecompiled(kProgram, kHoldsProgram,
                                          "holds_program", ""));
}

constexpr const char* kChecker =
    "checker chk;\n"
    "endchecker\n";
constexpr const char* kHoldsChecker =
    "module holds_checker;\n"
    "  chk c();\n"
    "endmodule\n";

TEST(SeparateCompilationBinding, CheckerNeverCompiledStopsTheBind) {
  EXPECT_TRUE(
      ReportedError(BindWithItsCellMissing(kHoldsChecker, "holds_checker"),
                    "cell 'chk' was not precompiled", 2, "33.5.3"));
}

TEST(SeparateCompilationBinding, CheckerHeldInALibraryCountsAsPrecompiled) {
  EXPECT_TRUE(BindsWithItsCellPrecompiled(kChecker, kHoldsChecker,
                                          "holds_checker", ""));
}

constexpr const char* kLoopGenerateTop =
    "module loop_top;\n"
    "  for (genvar i = 0; i < 2; i++) begin : g\n"
    "    leaf l();\n"
    "  end\n"
    "endmodule\n";

TEST(SeparateCompilationBinding, CellInALoopGenerateIsBound) {
  EXPECT_TRUE(
      BindsWithItsCellPrecompiled(kLeaf, kLoopGenerateTop, "loop_top", "leaf"));
}

TEST(SeparateCompilationBinding, CellInALoopGenerateIsCheckedBeforeBinding) {
  EXPECT_TRUE(
      ReportedError(BindWithItsCellMissing(kLoopGenerateTop, "loop_top"),
                    "cell 'leaf' was not precompiled", 3, "33.5.3"));
}

constexpr const char* kCaseGenerateTop =
    "module case_top;\n"
    "  case (1)\n"
    "    1: begin : g\n"
    "      leaf l();\n"
    "    end\n"
    "  endcase\n"
    "endmodule\n";

TEST(SeparateCompilationBinding, CellInACaseGenerateIsBound) {
  EXPECT_TRUE(
      BindsWithItsCellPrecompiled(kLeaf, kCaseGenerateTop, "case_top", "leaf"));
}

TEST(SeparateCompilationBinding, CellInACaseGenerateIsCheckedBeforeBinding) {
  EXPECT_TRUE(
      ReportedError(BindWithItsCellMissing(kCaseGenerateTop, "case_top"),
                    "cell 'leaf' was not precompiled", 4, "33.5.3"));
}

constexpr const char* kNestedGenerateTop =
    "module nested_top;\n"
    "  if (1) begin : outer\n"
    "    if (1) begin : inner\n"
    "      leaf l();\n"
    "    end\n"
    "  end\n"
    "endmodule\n";

TEST(SeparateCompilationBinding, CellInANestedGenerateIsBound) {
  EXPECT_TRUE(BindsWithItsCellPrecompiled(kLeaf, kNestedGenerateTop,
                                          "nested_top", "leaf"));
}

TEST(SeparateCompilationBinding, CellInANestedGenerateIsCheckedBeforeBinding) {
  EXPECT_TRUE(
      ReportedError(BindWithItsCellMissing(kNestedGenerateTop, "nested_top"),
                    "cell 'leaf' was not precompiled", 4, "33.5.3"));
}

TEST(SeparateCompilationBinding, ATopTheUnitDoesNotHoldIsReportedByName) {
  ConfigUnit u;
  ASSERT_TRUE(u.Parse("module top; endmodule\n"));
  Elaborator elab(u.arena, u.diag, u.cu);
  const std::vector<std::string_view> kTops = {"top", "nosuch"};
  EXPECT_EQ(elab.Elaborate(kTops), nullptr);
  EXPECT_TRUE(ReportedError(u.diag.Diagnostics(),
                            "top module 'nosuch' not found", 0, ""));
}

}  // namespace
