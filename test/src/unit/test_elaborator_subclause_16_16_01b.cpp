#include <gtest/gtest.h>

#include <format>
#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

const char* const kNoUniqueClockReport =
    "the property has no unique semantic leading clock";

const char* const kHeader =
    "module m;\n"
    "  wire clk1, clk2;\n"
    "  logic a, b;\n"
    "  assign clk2 = clk1;\n";

TEST(SemanticLeadingClockElaboration,
     AStaticStatementNeedsIdenticalLeadingClocks) {
  ElabFixture f;
  Elaborate(std::string(kHeader) +
                "  a1: assert property (@(clk1) a and @(clk2) b);\n"
                "  a2: assert property (@(clk1) a and @(clk1) b);\n"
                "endmodule\n",
            f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kNoUniqueClockReport, 5, "16.16.1"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNoUniqueClockReport, 6, "16.16.1"));
}

TEST(SemanticLeadingClockElaboration,
     AProceduralStatementNeedsTheInferredClockAlone) {
  ElabFixture f;
  Elaborate(std::string(kHeader) +
                "  always @(posedge clk1) begin\n"
                "    a3: assert property (a and @(posedge clk2) b);\n"
                "    a4: assert property (a and @(posedge clk1) b);\n"
                "  end\n"
                "endmodule\n",
            f);
  const char* const kInferredReport =
      "a multiclocked property may not take a contextually inferred "
      "leading clocking event";
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kInferredReport, 6, "16.16"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kInferredReport, 7, "16.16"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNoUniqueClockReport, 7, "16.16.1"));
}

TEST(SemanticLeadingClockElaboration, AClockChangeTakesNoInferredClock) {
  ElabFixture f;
  Elaborate(std::string(kHeader) +
                "  always @(posedge clk1) begin\n"
                "    a5: assert property (a ##1 @(posedge clk2) b);\n"
                "    a6: assert property (a ##1 @(posedge clk1) b);\n"
                "  end\n"
                "endmodule\n",
            f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a multiclocked property may not take a contextually inferred "
      "leading clocking event",
      6, "16.16"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 7));
}

std::string NestedInstances() {
  std::string src =
      std::string(kHeader) +
      "  sequence s0; @(posedge clk1) a ##1 b; endsequence\n"
      "  property p0; @(posedge clk1) a; endproperty\n"
      "  property q0; @(posedge clk1) a and @(posedge clk2) b; endproperty\n";
  for (int i = 1; i <= 5; ++i) {
    src += std::format(
        "  sequence s{0}; s{1}; endsequence\n"
        "  property p{0}; not p{1}; endproperty\n"
        "  property q{0}; not q{1}; endproperty\n",
        i, i - 1);
  }
  return src;
}

TEST(SemanticLeadingClockElaboration, AnInstanceNestedDeepGivesItsClock) {
  ElabFixture f;
  Elaborate(NestedInstances() +
                "  assert property (s5);\n"
                "  assert property (p5);\n"
                "endmodule\n",
            f);
  EXPECT_FALSE(f.has_errors);
}

TEST(SemanticLeadingClockElaboration, TwoClocksOfAnInstanceNestedDeepAreSeen) {
  ElabFixture f;
  const std::string kSrc = NestedInstances() +
                           "  assert property (@(posedge clk1) p5);\n"
                           "  assert property (@(posedge clk1) q5);\n"
                           "endmodule\n";
  Elaborate(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoUniqueClockReport,
                            LineHolding(kSrc, "clk1) q5"), "16.16.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
}

TEST(SemanticLeadingClockElaboration, ACycleOfUnclockedSequencesGivesNoClock) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  sequence s1; s2; endsequence\n"
      "  sequence s2; s1; endsequence\n"
      "  assert property (s1);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "cyclic dependency among named sequences involving \"s1\"", 2, "16.8"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "cyclic dependency among named sequences involving \"s2\"", 3, "16.8"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "concurrent assertion has no leading clocking event", 4, "16.16"));
}

TEST(SemanticLeadingClockElaboration, AnInstanceCarriesItsBodysClocks) {
  ElabFixture f;
  Elaborate(std::string(kHeader) +
                "  property two;\n"
                "    @(clk1) a and @(clk2) b;\n"
                "  endproperty\n"
                "  sequence switching;\n"
                "    @(posedge clk1) a ##1 @(negedge clk1) b;\n"
                "  endsequence\n"
                "  a5: assert property (two);\n"
                "  c1: cover property (switching);\n"
                "endmodule\n",
            f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kNoUniqueClockReport, 11, "16.16.1"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNoUniqueClockReport, 12, "16.16.1"));
}

}  // namespace
