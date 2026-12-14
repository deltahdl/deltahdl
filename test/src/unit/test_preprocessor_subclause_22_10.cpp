#include <gtest/gtest.h>

#include <algorithm>
#include <string>
#include <string_view>

#include "fixture_preprocessor.h"
#include "helpers_next_module_directives.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

using namespace delta;
namespace {

std::string PreprocessWithPP(const std::string& src, PreprocFixture& f,
                             Preprocessor& pp) {
  auto fid = f.mgr.AddFile("<test>", src);
  return pp.Preprocess(fid);
}

bool IsTaggedAsCell(const Preprocessor& pp, const std::string& name) {
  const auto& cells = pp.CellModuleNames();
  return std::find(cells.begin(), cells.end(), name) != cells.end();
}

std::string Squeeze(std::string_view text) {
  std::string out;
  for (char c : text) {
    if (c == ' ' || c == '\t' || c == '\n' || c == '\r') continue;
    out.push_back(c);
  }
  return out;
}

TEST(CelldefinePreprocessing, TagsModuleDeclaredInRegion) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module cellmod;\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "cellmod"));
}

TEST(CelldefinePreprocessing, TagsMacromoduleDeclaredInRegion) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "macromodule mm;\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "mm"));
}

TEST(CelldefinePreprocessing, NamelessHeaderInRegionTagsNothing) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module ;\n"
      "endmodule\n"
      "macromodule (input x);\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_TRUE(pp.CellModuleNames().empty());
}

TEST(CelldefinePreprocessing, TagsModuleWithParameterAndPortLists) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module and2 #(parameter int W = 1)\n"
      "            (input logic [W-1:0] a, b, output logic [W-1:0] y);\n"
      "  assign y = a & b;\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "and2"));
}

TEST(CelldefinePreprocessing, TagsModuleWithExplicitLifetime) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module automatic auto_cell;\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "auto_cell"));
}

TEST(CelldefinePreprocessing, TagsModuleWithEscapedName) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module \\cell$1 ;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "module \\plain$2 ;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "\\cell$1"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "\\plain$2"));
}

TEST(CelldefinePreprocessing, TagsNestedModuleDeclaration) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module outer_cell;\n"
      "  module inner_cell;\n"
      "  endmodule\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "outer_cell"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "inner_cell"));
}

TEST(CelldefinePreprocessing, TagsModuleSharingTheDirectiveLine) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = PreprocessWithPP(
      "`celldefine module sameline;\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "sameline"));
  EXPECT_NE(out.find("module sameline;"), std::string::npos);
}

TEST(CelldefinePreprocessing, DoesNotTagNonModuleDesignElements) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "interface iface;\n"
      "endinterface\n"
      "package pkg;\n"
      "endpackage\n"
      "program prog;\n"
      "endprogram\n"
      "primitive prim (output o, input i);\n"
      "  table 0 : 1; 1 : 0; endtable\n"
      "endprimitive\n"
      "checker chk;\n"
      "endchecker\n"
      "config cfg;\n"
      "endconfig\n"
      "module witness_cell;\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "witness_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "iface"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "pkg"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "prog"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "prim"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "chk"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "cfg"));
}

TEST(CelldefinePreprocessing, DoesNotTagModuleDeclaredBeforeAnyDirective) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "module plain;\n"
      "endmodule\n"
      "`celldefine\n"
      "module witness_cell;\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "witness_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "plain"));
}

TEST(CelldefinePreprocessing, LongerNameStartingWithCelldefineIsAMacro) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = PreprocessWithPP(
      "`define celldefine_region wire tag_expanded;\n"
      "`celldefine_region\n"
      "module not_a_cell;\n"
      "endmodule\n"
      "`celldefine\n"
      "module witness_cell;\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(Squeeze(out).find("wiretag_expanded;"), std::string::npos);
  EXPECT_TRUE(IsTaggedAsCell(pp, "witness_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "not_a_cell"));
}

TEST(CelldefinePreprocessing, LongerNameStartingWithEndcelldefineIsAMacro) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = PreprocessWithPP(
      "`define endcelldefine_now wire done_expanded;\n"
      "`celldefine\n"
      "`endcelldefine_now\n"
      "module still_a_cell;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "module after_real_end;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(Squeeze(out).find("wiredone_expanded;"), std::string::npos);
  EXPECT_TRUE(IsTaggedAsCell(pp, "still_a_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "after_real_end"));
}

TEST(CelldefinePreprocessing, UnmatchedEndcelldefineIsHarmless) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`endcelldefine\n"
      "module plain;\n"
      "endmodule\n"
      "`celldefine\n"
      "module witness_cell;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "witness_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "plain"));
}

TEST(CelldefinePreprocessing, UnmatchedCelldefineKeepsTaggingToEnd) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module first_cell;\n"
      "endmodule\n"
      "module last_cell;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(NextModuleIsACell(pp, f.mgr));
  EXPECT_TRUE(IsTaggedAsCell(pp, "first_cell"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "last_cell"));
}

TEST(CelldefinePreprocessing, RepeatedCelldefineDoesNotNest) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "`celldefine\n"
      "module inner_cell;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "module after_one_end;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "inner_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "after_one_end"));
}

TEST(CelldefinePreprocessing, RepeatedEndcelldefineIsHarmless) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module witness_cell;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "`endcelldefine\n"
      "module plain;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "witness_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "plain"));
}

TEST(CelldefinePreprocessing, MultiplePairsEachTagOnlyTheirOwnModules) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module cell_a;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "module plain_b;\n"
      "endmodule\n"
      "`celldefine\n"
      "module cell_c;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "module plain_d;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_FALSE(NextModuleIsACell(pp, f.mgr));
  EXPECT_TRUE(IsTaggedAsCell(pp, "cell_a"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "cell_c"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "plain_b"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "plain_d"));
}

TEST(CelldefinePreprocessing, LaterOfTwoDirectivesOnOneLineWins) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module first_cell;\n"
      "endmodule\n"
      "`endcelldefine `celldefine\n"
      "module second_cell;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "module plain;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "first_cell"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "second_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "plain"));
}

TEST(CelldefinePreprocessing, UndefinedUsageAfterTheDirectiveIsReported) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine `NOPE\n"
      "module cell;\n"
      "endmodule\n",
      f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undefined macro 'NOPE'", 1,
                            "22.5.1"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "cell"));
}

TEST(CelldefinePreprocessing, MultiplePairsSpanningTwoFiles) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module a_cell;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "module a_plain;\n"
      "endmodule\n",
      f, pp);
  PreprocessWithPP(
      "`celldefine\n"
      "module b_cell;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "module b_plain;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_FALSE(NextModuleIsACell(pp, f.mgr));
  EXPECT_TRUE(IsTaggedAsCell(pp, "a_cell"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "b_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "a_plain"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "b_plain"));
}

TEST(CelldefinePreprocessing, MostRecentOccurrenceCarriesAcrossFiles) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  EXPECT_FALSE(NextModuleIsACell(pp, f.mgr));
  PreprocessWithPP("`celldefine\n", f, pp);
  EXPECT_TRUE(NextModuleIsACell(pp, f.mgr));
  PreprocessWithPP(
      "module cross_file_cell;\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(NextModuleIsACell(pp, f.mgr));
  PreprocessWithPP(
      "module cross_file_plain;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "cross_file_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "cross_file_plain"));
}

TEST(CelldefinePreprocessing, CelldefineInsideModuleIsAccepted) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "module t;\n"
      "`celldefine\n"
      "endmodule\n"
      "module after_t;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(NextModuleIsACell(pp, f.mgr));
  EXPECT_FALSE(IsTaggedAsCell(pp, "t"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "after_t"));
}

TEST(CelldefinePreprocessing, EndcelldefineInsideModuleIsAccepted) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module t;\n"
      "`endcelldefine\n"
      "endmodule\n"
      "module after_t;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_FALSE(NextModuleIsACell(pp, f.mgr));
  EXPECT_TRUE(IsTaggedAsCell(pp, "t"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "after_t"));
}

TEST(CelldefinePreprocessing, CelldefineInsideProceduralBlockIsAccepted) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "module t;\n"
      "  initial begin\n"
      "`celldefine\n"
      "    $display(\"body\");\n"
      "  end\n"
      "endmodule\n"
      "module after_t;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_FALSE(IsTaggedAsCell(pp, "t"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "after_t"));
}

TEST(CelldefinePreprocessing, CelldefineInsidePackageIsAccepted) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "package p;\n"
      "  localparam int K = 1;\n"
      "`celldefine\n"
      "endpackage\n"
      "module in_cell;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "in_cell"));
}

TEST(CelldefinePreprocessing, CelldefineOnFinalLineWithoutNewline) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "module plain;\n"
      "endmodule\n"
      "`celldefine",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(NextModuleIsACell(pp, f.mgr));
  EXPECT_FALSE(IsTaggedAsCell(pp, "plain"));
}

TEST(CelldefinePreprocessing, CelldefineInSkippedBranchDoesNotOccur) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`ifdef NEVER_DEFINED\n"
      "`celldefine\n"
      "`endif\n"
      "module plain;\n"
      "endmodule\n"
      "`celldefine\n"
      "module witness_cell;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "witness_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "plain"));
}

TEST(CelldefinePreprocessing, EndcelldefineInSkippedBranchDoesNotOccur) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "`ifdef NEVER_DEFINED\n"
      "`endcelldefine\n"
      "`endif\n"
      "module still_a_cell;\n"
      "endmodule\n"
      "`endcelldefine\n"
      "module after_real_end;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "still_a_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "after_real_end"));
}

TEST(CelldefinePreprocessing, DirectivesLeaveNoTextBehind) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = PreprocessWithPP("`celldefine\n`endcelldefine\n", f, pp);
  EXPECT_TRUE(Squeeze(out).empty());
}

TEST(CelldefinePreprocessing, TextAfterEndcelldefineSurvives) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = PreprocessWithPP("`endcelldefine wire x;\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("wire x;"), std::string::npos);
}

TEST(CelldefinePreprocessing, ResetallEndsTheCellRegion) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module witness_cell;\n"
      "endmodule\n"
      "`resetall\n"
      "module afterreset;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_FALSE(NextModuleIsACell(pp, f.mgr));
  EXPECT_TRUE(IsTaggedAsCell(pp, "witness_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "afterreset"));
}

TEST(CelldefinePreprocessing, CelldefineAfterResetallOpensNewRegion) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "`resetall\n"
      "module afterreset;\n"
      "endmodule\n"
      "`celldefine\n"
      "module reopened_cell;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(NextModuleIsACell(pp, f.mgr));
  EXPECT_TRUE(IsTaggedAsCell(pp, "reopened_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "afterreset"));
}

TEST(Preprocessor, CellMarkPastAnyWhiteSpaceAndLifetime) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`celldefine\n"
      "module\tc1;\nendmodule\n"
      "macromodule static c2;\nendmodule\n"
      "module\n  c3;\nendmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "c1"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "c2"));
  EXPECT_TRUE(IsTaggedAsCell(pp, "c3"));
}

TEST(CelldefinePreprocessing, DISABLED_TagsModuleHeaderProducedByAMacro) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`define HEADER module from_macro;\n"
      "`celldefine\n"
      "`HEADER\n"
      "endmodule\n"
      "`endcelldefine\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "from_macro"));
}

struct CellRegionPlace {
  const char* opener;
  const char* closer;
};

TEST(CelldefinePreprocessing, BothDirectivesAcceptedInsideAnyElement) {
  for (const auto& p : {
           CellRegionPlace{"interface i;\n", "endinterface\n"},
           CellRegionPlace{"program g;\n", "endprogram\n"},
           CellRegionPlace{"checker c;\n", "endchecker\n"},
           CellRegionPlace{"class k;\n", "endclass\n"},
           CellRegionPlace{"class k;\nfunction void f();\n",
                           "endfunction\nendclass\n"},
           CellRegionPlace{"module m;\ntask t();\n", "endtask\nendmodule\n"},
           CellRegionPlace{"module m;\nfunction void f();\n",
                           "endfunction\nendmodule\n"},
           CellRegionPlace{"module m;\ngenerate\n", "endgenerate\nendmodule\n"},
           CellRegionPlace{"module m;\nfor (genvar i = 0; i < 2; i++) begin\n",
                           "end\nendmodule\n"},
           CellRegionPlace{"module m;\nif (1) begin\n", "end\nendmodule\n"},
       }) {
    PreprocFixture f;
    Preprocessor pp(f.mgr, f.diag, {});
    PreprocessWithPP(
        std::string(p.opener) + "`celldefine\n`endcelldefine\n" + p.closer, f,
        pp);
    EXPECT_FALSE(f.diag.HasErrors()) << p.opener;
  }
}

}  // namespace
