#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>

#include "fixture_parser.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

void ExpectReportedAt(const ParseResult& r, const std::string& message,
                      std::initializer_list<uint32_t> reported,
                      std::initializer_list<uint32_t> clean) {
  for (uint32_t line : reported) {
    EXPECT_TRUE(ReportedError(r.diags, message, line, "A.2.11"))
        << "line " << line;
  }
  for (uint32_t line : clean) {
    EXPECT_FALSE(ReportedError(r.diags, message, line, "A.2.11"))
        << "line " << line;
  }
}

TEST(CovergroupItemSyntax, ADollarStandsForOneBoundOfARangeAlone) {
  auto r = Parse(
      "module m;\n"
      "  int x;\n"
      "  covergroup cg;\n"
      "    coverpoint x {\n"
      "      bins all = { [$:$] };\n"
      "      bins near = { [$ +/- 2] };\n"
      "      bins pct = { [$ +%- 10] };\n"
      "      bins lo = { [$:4] };\n"
      "      bins hi = { [5:$] };\n"
      "    }\n"
      "  endgroup\n"
      "endmodule\n");
  ExpectReportedAt(
      r, "'$' stands for one bound of a '[ lo : hi ]' value range alone",
      {5, 6, 7}, {8, 9});
}

TEST(CovergroupItemSyntax, ACrossListsItsItemsWithACommaBetweenEachTwo) {
  auto r = Parse(
      "module m;\n"
      "  int a, b;\n"
      "  covergroup cg;\n"
      "    coverpoint a;\n"
      "    coverpoint b;\n"
      "    c1: cross a, b,;\n"
      "    c2: cross , a, , b;\n"
      "    c3: cross a, , b;\n"
      "    c4: cross a, b;\n"
      "    c5: cross;\n"
      "  endgroup\n"
      "endmodule\n");
  ExpectReportedAt(
      r, "a cross lists its items with one ',' between each two of them",
      {6, 7, 8}, {9, 10});
  EXPECT_TRUE(ReportedError(
      r.diags, "a cross shall list at least two coverage points", 10, "19.6"));
}

TEST(CovergroupItemSyntax, ACrossTakesNoDataType) {
  auto r = Parse(
      "module m;\n"
      "  int a, b;\n"
      "  covergroup cg;\n"
      "    coverpoint a;\n"
      "    coverpoint b;\n"
      "    int c1 : cross a, b;\n"
      "    bit [3:0] cp : coverpoint a;\n"
      "    c2 : cross a, b;\n"
      "  endgroup\n"
      "endmodule\n");
  ExpectReportedAt(r,
                   "a cross takes no data type; one is written before a "
                   "coverpoint's label alone",
                   {6}, {7, 8});
}

TEST(CovergroupItemSyntax, ATokenAfterACompleteItemIsReported) {
  auto r = Parse(
      "module m;\n"
      "  int a, b;\n"
      "  bit en;\n"
      "  covergroup cg;\n"
      "    option.goal = 90 90;\n"
      "    coverpoint a b;\n"
      "    coverpoint b iff (en) a { }\n"
      "    cross a, b iff (en) b;\n"
      "    option.weight = 2;\n"
      "    coverpoint en iff (b) { }\n"
      "  endgroup\n"
      "endmodule\n");
  const std::string kComplete = "a covergroup item is complete here; '";
  const std::string kTail = "' is not part of it";
  ExpectReportedAt(r, kComplete + "90" + kTail, {5}, {});
  ExpectReportedAt(r, kComplete + "b" + kTail, {6, 8}, {});
  ExpectReportedAt(r, kComplete + "a" + kTail, {7}, {});
  for (uint32_t line : {9u, 10u}) {
    EXPECT_FALSE(ReportedError(r.diags, kComplete, line, "A.2.11"))
        << "line " << line;
  }
}

TEST(CovergroupItemSyntax, TheEndOfTheFileIsNoTokenAfterAnItem) {
  auto r = Parse(
      "module m;\n"
      "  int a;\n"
      "  covergroup cg;\n"
      "    coverpoint a");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected 'endgroup', got EOF", 4, "19.3"));
  EXPECT_TRUE(
      ReportedError(r.diags, "expected 'endmodule', got EOF", 4, "23.2"));
  EXPECT_FALSE(ReportedError(r.diags, "a covergroup item is complete here", 4,
                             "A.2.11"));
}

TEST(CovergroupItemSyntax, ANegationTakesABinsofCondition) {
  auto r = Parse(
      "module m;\n"
      "  int a, b;\n"
      "  covergroup cg;\n"
      "    coverpoint a { bins lo = {[0:3]}; }\n"
      "    coverpoint b { bins lo = {[0:3]}; }\n"
      "    c1: cross a, b {\n"
      "      bins x = ! (binsof(a) && binsof(b));\n"
      "      bins y = ! binsof(a.lo);\n"
      "    }\n"
      "  endgroup\n"
      "endmodule\n");
  ExpectReportedAt(r,
                   "'!' negates a binsof select_condition; 'binsof' follows it",
                   {7}, {8});
}

TEST(CovergroupItemSyntax, ABinsofNamesWhatItSelects) {
  auto r = Parse(
      "module m;\n"
      "  int a, b;\n"
      "  covergroup cg;\n"
      "    coverpoint a;\n"
      "    coverpoint b;\n"
      "    c1: cross a, b {\n"
      "      bins x = binsof();\n"
      "      bins y = binsof(a);\n"
      "    }\n"
      "  endgroup\n"
      "endmodule\n");
  ExpectReportedAt(r,
                   "binsof names a coverpoint, a coverpoint's bin or a "
                   "variable; none is written",
                   {7}, {8});
}

TEST(CovergroupItemSyntax, ABinIsNamed) {
  auto r = Parse(
      "module m;\n"
      "  int a, b;\n"
      "  covergroup cg;\n"
      "    coverpoint a {\n"
      "      bins = { 1 };\n"
      "      bins [] = { [0:3] };\n"
      "      bins one = { 1 };\n"
      "    }\n"
      "    coverpoint b;\n"
      "    c1: cross a, b {\n"
      "      ignore_bins = binsof(a);\n"
      "      bins pair = binsof(b);\n"
      "    }\n"
      "  endgroup\n"
      "endmodule\n");
  ExpectReportedAt(r,
                   "a bin is named; a bin_identifier follows its bins keyword",
                   {5, 6, 11}, {7, 12});
}

TEST(CovergroupItemSyntax, AnUnparenthesizedCoverageEventIsAName) {
  auto r = Parse(
      "module m;\n"
      "  logic clk, en;\n"
      "  logic [1:0] w;\n"
      "  int x;\n"
      "  covergroup cg1 @ clk + 1;\n"
      "    coverpoint x;\n"
      "  endgroup\n"
      "  covergroup cg2 @ w[0];\n"
      "    coverpoint x;\n"
      "  endgroup\n"
      "  covergroup cg3 @ clk;\n"
      "    coverpoint x;\n"
      "  endgroup\n"
      "  covergroup cg4 @ m.u[0].clk;\n"
      "    coverpoint x;\n"
      "  endgroup\n"
      "  covergroup cg5 @ (posedge clk iff en);\n"
      "    coverpoint x;\n"
      "  endgroup\n"
      "endmodule\n");
  const char* const kMessage =
      "an unparenthesized clocking event is '@' and a name; an expression is "
      "parenthesized";
  for (uint32_t line : {5u, 8u}) {
    EXPECT_TRUE(ReportedError(r.diags, kMessage, line, "A.6.5"))
        << "line " << line;
  }
  for (uint32_t line : {11u, 14u, 17u}) {
    EXPECT_FALSE(ReportedError(r.diags, kMessage, line, "A.6.5"))
        << "line " << line;
  }
}

TEST(CovergroupItemSyntax, ANameFromTheRootIsAnUnparenthesizedCoverageEvent) {
  auto r = Parse(
      "module m;\n"
      "  logic clk;\n"
      "  int x;\n"
      "  covergroup cg1 @ $root.m.clk;\n"
      "    coverpoint x;\n"
      "  endgroup\n"
      "  covergroup cg2 @ $root.m.clk + 1;\n"
      "    coverpoint x;\n"
      "  endgroup\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "an unparenthesized clocking event is '@' and a "
                            "name; an expression is parenthesized",
                            7, "A.6.5"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(CovergroupItemSyntax, ABlockEventTakesNoOtherSystemNameThanTheRoot) {
  auto r = Parse(
      "module m;\n"
      "  task t; endtask\n"
      "  covergroup cg1 @@(begin $root.m.t);\n"
      "  endgroup\n"
      "  covergroup cg2 @@(begin $display);\n"
      "  endgroup\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "identifier '$display' shall not begin with '$'", 5, "5.6"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(CovergroupItemSyntax, ADerivedCovergroupTakesNoBlockEvent) {
  auto r = Parse(
      "class D extends B;\n"
      "  covergroup extends cg1;\n"
      "  endgroup\n"
      "  covergroup extends cg2 @@(begin run);\n"
      "  endgroup\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "a covergroup that extends a base declares no port list", 4,
      "A.2.11"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(CovergroupItemSyntax, AnOptionWithoutItsSemicolonLeavesEndgroupRead) {
  auto r = Parse(
      "module m;\n"
      "  covergroup cg;\n"
      "    option.goal = 90\n"
      "  endgroup\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "a covergroup item is complete here; 'endgroup' is "
                            "not part of it",
                            4, "A.2.11"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(CovergroupItemSyntax, AnOptionAtTheEndOfTheFileLacksItsEndgroup) {
  auto r = Parse(
      "module m;\n"
      "  covergroup cg;\n"
      "    option.goal = 90");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected 'endgroup', got EOF", 3, "19.3"));
  EXPECT_TRUE(
      ReportedError(r.diags, "expected 'endmodule', got EOF", 3, "23.2"));
}

void ExpectNoExpressionAt(const std::string& tail, uint32_t line) {
  auto r = Parse(
      "module m;\n"
      "  int x;\n"
      "  covergroup cg;\n"
      "    coverpoint" +
      tail);
  EXPECT_TRUE(ReportedError(
      r.diags, "a coverpoint covers an expression; none is written", line,
      "A.2.11"))
      << tail;
}

TEST(CovergroupItemSyntax, ACoverpointThatEndsBeforeItsExpressionIsReported) {
  ExpectNoExpressionAt(" iff (x);\n  endgroup\nendmodule\n", 4);
  ExpectNoExpressionAt("\n  endgroup\nendmodule\n", 5);
  ExpectNoExpressionAt("", 4);
}

TEST(CovergroupItemSyntax, AGuardWithNothingBehindIffIsReported) {
  auto r = Parse(
      "module m;\n"
      "  int x;\n"
      "  covergroup cg;\n"
      "    a: coverpoint x iff;\n"
      "    b: coverpoint x iff (x > 1);\n"
      "  endgroup\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "a coverage guard is written 'iff ( expression )'",
                            4, "A.2.11"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(CovergroupItemSyntax, ABracketThatOpensNoRepetitionIsReported) {
  auto r = Parse(
      "module m;\n"
      "  int x;\n"
      "  covergroup cg;\n"
      "    coverpoint x {\n"
      "      bins a = (1 [*3] => 2);\n"
      "      bins b = (1 [3] => 2);\n"
      "    }\n"
      "  endgroup\n"
      "endmodule\n");
  EXPECT_FALSE(ErrorOnLine(r.diags, 5));
  EXPECT_TRUE(ErrorOnLine(r.diags, 6));
}

TEST(CovergroupItemSyntax, ACrossCutOffByTheEndIsReported) {
  for (const char* rest : {"", " {"}) {
    auto r = Parse(std::string("module m;\n"
                               "  int x, y;\n"
                               "  covergroup cg;\n"
                               "    cross x, y") +
                   rest);
    EXPECT_TRUE(
        ReportedError(r.diags, "expected 'endgroup', got EOF", 4, "19.3"))
        << rest;
    EXPECT_EQ(ReportedError(r.diags, "expected '}', got EOF", 4, "A.2.11"),
              *rest != '\0')
        << rest;
    EXPECT_TRUE(
        ReportedError(r.diags, "expected 'endmodule', got EOF", 4, "23.2"))
        << rest;
  }
}

}  // namespace
