#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct DesignLine {
  std::string_view text;
  bool reported;
};

void ExpectReportedOnlyOnMarkedLines(std::string_view head,
                                     const std::vector<DesignLine>& lines,
                                     std::string_view tail) {
  std::string src(head);
  std::vector<uint32_t> expected;
  for (const DesignLine& line : lines) {
    if (line.reported) {
      expected.push_back(
          static_cast<uint32_t>(std::ranges::count(src, '\n') + 1));
    }
    src += line.text;
    src += '\n';
  }
  src += tail;
  ElabFixture f;
  ElaborateSrc(src, f);
  for (uint32_t at : expected) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "unsized constant is not allowed in a concatenation", at, "11.4.12"))
        << at << "\n"
        << src;
  }
  EXPECT_EQ(std::size_t{f.diag.ErrorCount()}, expected.size())
      << ErrorsOf(f.diag.Diagnostics()) << src;
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedInConcurrentAssertionText) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  logic clk;\n"
      "  logic [12:0] a;\n"
      "  logic [3:0] b;\n"
      "  typedef struct packed { logic [3:0] x; logic [8:0] y; } S;\n",
      {{"  assert property (@(posedge clk) a == {4'h1, 9});", true},
       {"  assert property (@(posedge clk) a == {4'h1, 9} |-> b);", true},
       {"  assume property (@(posedge clk) a == {4'h1, 'h9});", true},
       {"  cover property (@(posedge clk) a == {(9), 4'h1});", true},
       {"  restrict property (@(posedge clk) a == {b, {4'h1, 9}});", true},
       {"  cover sequence (@(posedge clk) a == {4'h1, 9} ##1 b);", true},
       {"  assert property (@(posedge clk) a == $countones({4'h1, 9}));", true},
       {"  assert property (@(posedge clk) a == S'{default: {4'h1, 9}});",
        true},
       {"  assert property (@(posedge clk) b) else "
        "$display(\"%0d\", {4'h1, 9});",
        true},
       {"  assert property (@(posedge clk) a == {4'h1, 9'd9});", false},
       {"  assert property (@(posedge clk) b inside {1, 9});", false},
       {"  assume property (@(posedge clk) b dist {1 := 1, 9 := 2});", false},
       {"  assert property (@(posedge clk) a == {4'h1, $past(a, 2)});", false},
       {"  assert property (@(posedge clk) a == {2{b}});", false},
       {"  assert property (@(posedge clk) a == S'{4'h1, 9});", false},
       {"  assert property (@(posedge clk) a == S'{x: 4'h1, y: {5'd1, "
        "4'h2}});",
        false},
       {"  assert property (@(posedge clk) a == S'{4'h1, {5'd1, 4'h2}});",
        false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedOnceInProceduralAssertions) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  logic clk;\n"
      "  logic [12:0] a;\n"
      "  logic b;\n"
      "  always @(posedge clk) begin\n",
      {{"    assert property (a == {4'h1, 9});", true},
       {"    assert property (a == {4'h1, 9} |-> b);", true},
       {"    assert (a == {4'h1, 9});", true},
       {"    assert property (a == {4'h1, 9'd9});", false}},
      "  end\n"
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedInPropertyAndSequenceDeclarations) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  logic clk;\n"
      "  logic [12:0] a;\n"
      "  logic b;\n",
      {{"  property p1(logic [12:0] v = {4'h1, 9}); @(posedge clk) a == v; "
        "endproperty",
        true},
       {"  property p2; @(posedge clk) a == {4'h1, 9} |=> b; endproperty",
        true},
       {"  property p3; @(posedge clk) a == {4'h1, 9}; endproperty", true},
       {"  sequence s1; a == {4'h1, 9} ##1 b; endsequence", true},
       {"  sequence s2(v = {4'h1, 9}); a == v; endsequence", true},
       {"  property p4; @(posedge clk) a == {4'h1, 9'd9}; endproperty", false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedConstantReportedInClockingBlocks) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  logic clk;\n"
      "  logic [12:0] a;\n"
      "  logic b, c, w;\n",
      {{"  clocking cb1 @(posedge clk iff (a == {4'h1, 9}));", true},
       {"    default input #({4'h1, 9}) output #1;", true},
       {"    input #({4'h1, 9}) b;", true},
       {"    input #1 output #({4'h1, 9}) c;", true},
       {"    output #({4'h1, 9}) w;", true},
       {"    input x = {a[3:0], 9};", true},
       {"    property cp; a == {4'h1, 9}; endproperty", true},
       {"    input #1 y = {a[3:0], 9'd9};", false},
       {"  endclocking", false},
       {"  clocking cb2 @(posedge clk);", false},
       {"    default input #1 output #({4'h1, 9});", true},
       {"  endclocking", false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedInLetsDisableIffAndElaborationTasks) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  logic r;\n"
      "  logic [12:0] a;\n",
      {{"  let l1 = a == {4'h1, 9};", true},
       {"  let l2(v = {4'h1, 9}) = a == v;", true},
       {"  default disable iff (r == {4'h1, 9});", true},
       {"  $info(\"%0d\", {4'h1, 9});", true},
       {"  let l3 = a == {4'h1, 9'd9};", false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     ConcatenationUnderAPatternsDefaultKeyIsNotAnElementList) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  typedef struct packed { logic [3:0] x; logic [8:0] y; } S;\n"
      "  S s1;\n"
      "  int m2 [2][2];\n"
      "  initial begin\n",
      {{"    s1 = '{default: {4'h1, 9}};", true},
       {"    s1 = '{x: 4'h1, y: {5'd1, 4'h2}};", false},
       {"    m2 = '{{1, 2}, {3, 4}};", false}},
      "  end\n"
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedConstantReportedInPortDefaults) {
  ExpectReportedOnlyOnMarkedLines(
      "module s(\n",
      {{"  input logic [12:0] a = {4'h1, 9},", true},
       {"  input logic [12:0] b = {4'h1, 9'd9}", false}},
      ");\n"
      "endmodule\n"
      "module t;\n"
      "  s u();\n"
      "endmodule\n");
}

}  // namespace
