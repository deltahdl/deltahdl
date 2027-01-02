#include <gtest/gtest.h>

#include <string>
#include <utility>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(EdgeSensitiveStateDependentPathElaboration,
     FullPathWithDataSourceElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input en, clk, d, output q);\n"
      "  specify\n"
      "    if (en) (posedge clk *> (q : d)) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     CoexistingUniqueByEdgeElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input c, clk, output q);\n"
      "  specify\n"
      "    if (c) (posedge clk => q) = 1;\n"
      "    if (c) (negedge clk => q) = 2;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     InconsistentPortReferenceIsIllegal) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input reset, output [3:0] q);\n"
      "  reg [3:0] data;\n"
      "  specify\n"
      "    if (reset) (posedge clk *> (q[3:0] : data)) = (10, 5);\n"
      "    if (!reset) (posedge clk *> (q[0] : data)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "bit-select, or part-select)",
                            5, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     EntirePortVsBitSelectIsIllegal) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input reset, output [3:0] q);\n"
      "  reg [3:0] data;\n"
      "  specify\n"
      "    if (reset) (posedge clk *> (q : data)) = (10, 5);\n"
      "    if (!reset) (posedge clk *> (q[0] : data)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "bit-select, or part-select)",
                            5, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     InconsistentSourceReferenceIsIllegal) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [3:0] clk, input reset, output q);\n"
      "  reg data;\n"
      "  specify\n"
      "    if (reset) (posedge clk[3:0] => (q : data)) = (10, 5);\n"
      "    if (!reset) (posedge clk[0] => (q : data)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "bit-select, or part-select)",
                            5, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     ConsistentPartSelectReferenceElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input reset, output [3:0] q);\n"
      "  reg [3:0] data;\n"
      "  specify\n"
      "    if (reset) (posedge clk *> (q[3:0] : data)) = (10, 5);\n"
      "    if (!reset) (posedge clk *> (q[3:0] : data)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     DuplicateEdgeAndConditionIsIllegal) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input c, output q);\n"
      "  reg d;\n"
      "  specify\n"
      "    if (c) (posedge clk => (q : d)) = (10, 5);\n"
      "    if (c) (posedge clk => (q : d)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "must be made unique by edge, condition, or both",
                            5, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     DistinctBitSelectPathsElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input c, output [1:0] q);\n"
      "  reg d;\n"
      "  specify\n"
      "    if (c) (posedge clk => (q[0] : d)) = (10, 5);\n"
      "    if (c) (posedge clk => (q[1] : d)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     DuplicateBitSelectPathIsIllegal) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input c, output [1:0] q);\n"
      "  reg d;\n"
      "  specify\n"
      "    if (c) (posedge clk => (q[0] : d)) = (10, 5);\n"
      "    if (c) (posedge clk => (q[0] : d)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "must be made unique by edge, condition, or both",
                            5, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     DuplicateSpecparamIndexPathIsIllegal) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input c, output [3:0] q);\n"
      "  specparam SEL = 1;\n"
      "  reg d;\n"
      "  specify\n"
      "    if (c) (posedge clk => (q[SEL] : d)) = (10, 5);\n"
      "    if (c) (posedge clk => (q[SEL] : d)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "must be made unique by edge, condition, or both",
                            6, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     IndexedPartSelectReferenceElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input reset, output [3:0] q);\n"
      "  reg [3:0] data;\n"
      "  specify\n"
      "    if (reset) (posedge clk *> (q[1+:2] : data)) = (10, 5);\n"
      "    if (!reset) (posedge clk *> (q[1+:2] : data)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     InconsistentReferenceAcrossSpecifyBlocksIsIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input clk, input reset, output [3:0] q);\n"
      "  reg [3:0] data;\n"
      "  specify\n"
      "    if (reset) (posedge clk *> (q[3:0] : data)) = (10, 5);\n"
      "  endspecify\n"
      "  specify\n"
      "    if (!reset) (posedge clk *> (q[0] : data)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "bit-select, or part-select)",
                            7, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     DISABLED_DuplicateUnconditionalEdgePathIsIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input clk, output q);\n"
      "  reg d;\n"
      "  specify\n"
      "    (posedge clk => (q : d)) = 1;\n"
      "    (posedge clk => (q : d)) = 2;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "must be made unique by edge, condition, or both",
                            5, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     UnconditionalAndConditionalSameEdgeElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input c, output q);\n"
      "  reg d;\n"
      "  specify\n"
      "    (posedge clk => (q : d)) = 1;\n"
      "    if (c) (posedge clk => (q : d)) = 2;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     DuplicateAcrossSpecifyBlocksIsIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input clk, input c, output q);\n"
      "  reg d;\n"
      "  specify\n"
      "    if (c) (posedge clk => (q : d)) = (10, 5);\n"
      "  endspecify\n"
      "  specify\n"
      "    if (c) (posedge clk => (q : d)) = (15, 8);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "must be made unique by edge, condition, or both",
                            7, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     InconsistentReferenceUniqueByEdgeAloneIsIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input clk, input [3:0] d, output [3:0] q);\n"
      "  specify\n"
      "    (posedge clk *> (q : d)) = 1;\n"
      "    (negedge clk *> (q[0] : d)) = 2;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "bit-select, or part-select)",
                            4, "30.4.4.3"));
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     ConsistentReferenceUniqueByEdgeAloneElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input clk, input [3:0] d, output [3:0] q);\n"
      "  specify\n"
      "    (posedge clk *> (q[0] : d)) = 1;\n"
      "    (negedge clk *> (q[0] : d)) = 2;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

std::string TwoPaths(const std::string& first, const std::string& second) {
  return "interface Bus; logic en; endinterface\n"
         "module m #(parameter P = 1)(input [3:0] a, input clk, clk2, c, r,\n"
         "    output [3:0] q, output z, Bus p, Bus s);\n"
         "  function automatic logic odd(logic [3:0] v);\n"
         "    return v[0];\n"
         "  endfunction\n"
         "  specparam S = P, T = P + 1;\n"
         "  specify\n"
         "    " +
         first +
         "\n"
         "    " +
         second +
         "\n"
         "  endspecify\n"
         "endmodule\n";
}

void ExpectSecondPathReported(const std::string& first,
                              const std::string& second,
                              const std::string& message) {
  ElabFixture f;
  ElaborateSrc(TwoPaths(first, second), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 10, "30.4.4.3"))
      << first << " beside " << second;
}

void ExpectBothPathsAccepted(const std::string& first,
                             const std::string& second) {
  const std::string kInstance =
      "module top;\n"
      "  wire [3:0] a, q;\n"
      "  wire clk, clk2, c, r, z;\n"
      "  Bus p(), s();\n"
      "  m u(a, clk, clk2, c, r, q, z, p, s);\n"
      "endmodule\n";
  ElabFixture f;
  auto* design = ElaborateSrc(TwoPaths(first, second) + kInstance, f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << first << " beside " << second;
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     AConditionOfAnyFormWrittenTwiceIsIllegal) {
  const char* const kConditions[] = {
      "!c",
      "c && r",
      "c ? r : a[0]",
      "a[1:0] == 2'b10",
      "{c, r} == 2'b10",
      "{2{c}} == 2'b11",
      "odd(a)",
      "p.en",
      "c == (0:1:1)",
      "T",
  };
  for (const char* const kCondition : kConditions) {
    const std::string kPath =
        std::string("if (") + kCondition + ") (posedge clk => z) = 1;";
    ExpectSecondPathReported(kPath, kPath,
                             "must be made unique by edge, condition, or both");
  }
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     AConditionInParenthesesIsTheSameCondition) {
  ExpectSecondPathReported("if (c && r) (posedge clk => z) = 1;",
                           "if ((c && r)) (posedge clk => z) = 2;",
                           "must be made unique by edge, condition, or both");
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     ConditionsThatDifferInOnePartElaborate) {
  const std::pair<const char*, const char*> kConditions[] = {
      {"c && r", "c || r"},
      {"c ? r : a[0]", "c ? r : a[1]"},
      {"a[1:0] == 2'b10", "a[2:1] == 2'b10"},
      {"a[1:0] == 2'b10", "a[1] == 2'b10"},
      {"a[1] == 2'b10", "a[1:0] == 2'b10"},
      {"{c, r} == 2'b10", "{r, c} == 2'b10"},
      {"{2{c}} == 2'b11", "{2{r}} == 2'b11"},
      {"odd(a)", "odd({a[0], a[3:1]})"},
  };
  for (const auto& [kFirst, kSecond] : kConditions) {
    ExpectBothPathsAccepted(
        std::string("if (") + kFirst + ") (posedge clk => z) = 1;",
        std::string("if (") + kSecond + ") (posedge clk => z) = 2;");
  }
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     OnePathSharedByTwoStatementsIsIllegal) {
  const std::pair<const char*, const char*> kPaths[] = {
      {"(posedge clk, clk2 *> z)", "(posedge clk *> z)"},
      {"(posedge clk *> z)", "(posedge clk2, clk *> z)"},
      {"(posedge clk *> q, z)", "(posedge clk *> z)"},
      {"(posedge clk, clk2 *> z)", "(posedge clk2, clk *> z)"},
      {"(posedge clk *> q[2:1])", "(posedge clk *> q[1+:2])"},
      {"(posedge clk *> q[2-:2])", "(posedge clk *> q[1:0])"},
      {"(posedge clk *> q[3:0])", "(posedge clk *> q[1:0])"},
      {"(posedge clk => q[S])", "(posedge clk => q[S])"},
      {"(posedge clk => q[$bits(type(logic [1:0])) + S])",
       "(posedge clk => q[$bits(type(logic [1:0])) + S])"},
  };
  for (const auto& [kFirst, kSecond] : kPaths) {
    ExpectSecondPathReported(std::string("if (c) ") + kFirst + " = 1;",
                             std::string("if (c) ") + kSecond + " = 2;",
                             "must be made unique by edge, condition, or both");
  }
}

TEST(EdgeSensitiveStateDependentPathElaboration, PathsThatShareNoBitElaborate) {
  const std::pair<const char*, const char*> kPaths[] = {
      {"(posedge clk *> q[1:0])", "(posedge clk *> q[3:2])"},
      {"(posedge clk => q[0])", "(posedge clk *> q[3:1])"},
      {"(posedge clk *> q[1:0], z)", "(posedge clk2 *> q[1:0], z)"},
      {"(posedge clk => q[S])", "(posedge clk => q[T])"},
      {"(posedge clk => q[0])", "(posedge clk => q[S])"},
      {"(posedge clk => q[S])", "(posedge clk => q[0])"},
      {"(posedge clk => q[$bits(type(logic [1:0])) + S])",
       "(posedge clk => q[$bits(type(logic)) + S])"},
      {"(posedge clk => q[$bits(type(struct packed { logic [1:0] v; })) + S])",
       "(posedge clk => q[$bits(type(c)) + S])"},
      {"(posedge clk => q[$bits(type(c)) + S])",
       "(posedge clk => q[$bits(type(struct packed { logic [1:0] v; })) + S])"},
  };
  for (const auto& [kFirst, kSecond] : kPaths) {
    ExpectBothPathsAccepted(std::string("if (c) ") + kFirst + " = 1;",
                            std::string("if (c) ") + kSecond + " = 2;");
  }
}

TEST(EdgeSensitiveStateDependentPathElaboration,
     APortReferencedInAnotherFormByOneOfSeveralPathsIsIllegal) {
  ExpectSecondPathReported("if (r) (posedge clk, clk2 *> q[3:0]) = 1;",
                           "if (!r) (posedge clk *> q[0]) = 2;",
                           "bit-select, or part-select)");
  ExpectSecondPathReported("if (r) (posedge a[3:0], clk *> z) = 1;",
                           "if (!r) (posedge a[0] *> z) = 2;",
                           "bit-select, or part-select)");
}

}  // namespace
