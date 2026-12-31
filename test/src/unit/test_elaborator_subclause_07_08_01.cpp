#include <gtest/gtest.h>

#include <cstdint>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(DeclarationRangeParsing, AssocDimElaboratesWildcard) {
  ElabFixture f;
  auto* design = Elaborate("module m; int aa [*]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_TRUE(mod->variables[0].is_assoc);
}

TEST(DeclarationRangeParsing, WildcardIndexWidth32) {
  ElabFixture f;
  auto* design = Elaborate("module m; int aa [*]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto& v = design->top_modules[0]->variables[0];
  EXPECT_EQ(v.assoc_index_width, 32u);
}

TEST(DeclarationRangeParsing, WildcardNotStringIndex) {
  ElabFixture f;
  auto* design = Elaborate("module m; int aa [*]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto& v = design->top_modules[0]->variables[0];
  EXPECT_FALSE(v.is_string_index);
}

TEST(WildcardIndexType, ForeachOnWildcardThroughHierarchicalNameIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  initial foreach (m.aa[i]) begin end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wildcard associative array 'aa' may not be used "
                            "in a foreach loop",
                            3, "7.8.1"));
}

TEST(WildcardIndexType, ForeachOnWildcardIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  initial foreach (aa[i]) begin end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wildcard associative array 'aa' may not be used "
                            "in a foreach loop",
                            3, "7.8.1"));
}

TEST(WildcardIndexType, ForeachOnFixedArrayIsAllowed) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int arr[4];\n"
      "  initial foreach (arr[i]) begin end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(WildcardIndexType, FindIndexOnWildcardIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  int idx[$];\n"
      "  initial idx = aa.find_index with (item > 0);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'find_index' is not allowed on wildcard "
                            "associative array 'aa'",
                            4, "7.8.1"));
}

TEST(WildcardIndexType, FindFirstIndexOnWildcardIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  int idx[$];\n"
      "  initial idx = aa.find_first_index with (item > 0);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'find_first_index' is not allowed on wildcard "
                            "associative array 'aa'",
                            4, "7.8.1"));
}

TEST(WildcardIndexType, FindLastIndexOnWildcardIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  int idx[$];\n"
      "  initial idx = aa.find_last_index with (item > 0);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'find_last_index' is not allowed on wildcard "
                            "associative array 'aa'",
                            4, "7.8.1"));
}

TEST(WildcardIndexType, NonintegralIndexIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  initial aa[1.5] = 0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "nonintegral index is not allowed on wildcard "
                            "associative array 'aa'",
                            3, "7.8.1"));
}

TEST(WildcardIndexType, RealVariableIndexIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  real r;\n"
      "  initial aa[r] = 0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "nonintegral index is not allowed on wildcard "
                            "associative array 'aa'",
                            4, "7.8.1"));
}

TEST(WildcardIndexType, ShortrealVariableIndexIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  shortreal sr;\n"
      "  initial aa[sr] = 0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "nonintegral index is not allowed on wildcard "
                            "associative array 'aa'",
                            4, "7.8.1"));
}

TEST(WildcardIndexType, RealtimeVariableIndexIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  realtime rt;\n"
      "  initial aa[rt] = 0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "nonintegral index is not allowed on wildcard "
                            "associative array 'aa'",
                            4, "7.8.1"));
}

TEST(WildcardIndexType, UniqueIndexOnWildcardIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  int idx[$];\n"
      "  initial idx = aa.unique_index with (item > 0);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'unique_index' is not allowed on wildcard "
                            "associative array 'aa'",
                            4, "7.8.1"));
}

TEST(WildcardIndexType, IntegralIndexIsAllowed) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  initial aa[3] = 0;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(WildcardIndexType, ForeachOnWildcardInForkArmIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  initial begin\n"
      "    fork\n"
      "      foreach (aa[i]) begin end\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wildcard associative array 'aa' may not be used "
                            "in a foreach loop",
                            5, "7.8.1"));
}

TEST(WildcardIndexType, NonintegralIndexInForInitIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  int x;\n"
      "  integer i;\n"
      "  initial for (x = aa[1.5]; i < 0; i = i + 1) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "nonintegral index is not allowed on wildcard "
                            "associative array 'aa'",
                            5, "7.8.1"));
}

TEST(WildcardIndexType, NonintegralIndexInForStepIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  int x;\n"
      "  integer i;\n"
      "  initial for (i = 0; i < 0; x = aa[1.5]) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "nonintegral index is not allowed on wildcard "
                            "associative array 'aa'",
                            5, "7.8.1"));
}

TEST(WildcardIndexType, ForeachOnWildcardInAssertPassIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  initial assert (1) foreach (aa[i]) begin end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wildcard associative array 'aa' may not be used "
                            "in a foreach loop",
                            3, "7.8.1"));
}

TEST(WildcardIndexType, ForeachOnWildcardInAssertFailIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  initial assert (1) else foreach (aa[i]) begin end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wildcard associative array 'aa' may not be used "
                            "in a foreach loop",
                            3, "7.8.1"));
}

TEST(WildcardIndexType, ForeachOnWildcardInRandcaseItemIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  initial begin\n"
      "    randcase\n"
      "      1: foreach (aa[i]) begin end\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wildcard associative array 'aa' may not be used "
                            "in a foreach loop",
                            5, "7.8.1"));
}

TEST(WildcardIndexType, ForeachOnWildcardInRandsequenceCodeBlockIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  int aa[*];\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { foreach (aa[i]) begin end };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wildcard associative array 'aa' may not be used "
                            "in a foreach loop",
                            5, "7.8.1"));
}

TEST(WildcardIndexElaboration, RealIndexExpressionOfAnyFormRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int w [*];\n"
      "  real r;\n"
      "  initial begin\n"
      "    w[r * 2] = 1;\n"
      "    w[-r] = 1;\n"
      "    w[2 * r] = 1;\n"
      "    w[3 + 4] = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (uint32_t line = 5; line <= 7; ++line) {
    EXPECT_TRUE(ReportedError(diags,
                              "nonintegral index is not allowed on wildcard "
                              "associative array 'w'",
                              line, "7.8.1"));
  }
  for (const auto& d : diags) EXPECT_NE(d.loc.line, 8u) << d.message;
}

TEST(WildcardIndexElaboration, RealSelectCastAndCallIndexRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int w [*];\n"
      "  real ra [2];\n"
      "  int a [2];\n"
      "  typedef real r_t;\n"
      "  function real g(); return 1.0; endfunction\n"
      "  initial begin\n"
      "    w[ra[0]] = 1;\n"
      "    w[real'(2)] = 1;\n"
      "    w[g()] = 1;\n"
      "    w[r_t'(a[0])] = 1;\n"
      "    w[const'(ra[1])] = 1;\n"
      "    w[int'(ra[1])] = 1;\n"
      "    w[8'(a[1])] = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const char* const kReport =
      "nonintegral index is not allowed on wildcard associative array 'w'";
  for (uint32_t line = 8; line <= 12; ++line) {
    EXPECT_TRUE(ReportedError(diags, kReport, line, "7.8.1"));
  }
  for (uint32_t line = 13; line <= 14; ++line) {
    EXPECT_FALSE(ReportedError(diags, kReport, line, "7.8.1"));
  }
}

TEST(WildcardIndexElaboration, AMemberOfAnInnerStructureIsAnIntegralIndex) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  typedef struct {\n"
             "    struct { int x; } in;\n"
             "    bit [3:0] n;\n"
             "  } s_t;\n"
             "  s_t s;\n"
             "  int w [*];\n"
             "  initial begin\n"
             "    w[s.in.x] = 3;\n"
             "    w[s.n] = 4;\n"
             "  end\n"
             "endmodule\n"));
}

}  // namespace
