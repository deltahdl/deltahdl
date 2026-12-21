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

TEST(ConcatenationElaboration, UnsizedConstantReportedInCovergroups) {
  ExpectReportedOnlyOnMarkedLines(
      "package p;\n"
      "  covergroup pg (logic [12:0] w);\n",
      {{"    coverpoint {w[3:0], 9};", true},
       {"  endgroup", false},
       {"endpackage", false},
       {"class K;", false},
       {"  logic [12:0] v;", false},
       {"  covergroup kg;", false},
       {"    coverpoint {v[3:0], 9};", true},
       {"  endgroup", false},
       {"  function new(); kg = new; endfunction", false},
       {"endclass", false},
       {"module m;", false},
       {"  logic clk;", false},
       {"  logic [12:0] a;", false},
       {"  covergroup g1 (logic [12:0] w = {4'h1, 9})", true},
       {"      @(posedge clk iff (a == {4'h1, 9}));", true},
       {"    option.weight = $countones({4'h1, 9});", true},
       {"    c1: coverpoint {a[3:0], 9} {", true},
       {"      option.weight = $countones({4'h1, 9});", true},
       {"      bins b1[$countones({4'h1, 9})] = {[0:3]};", true},
       {"      bins b2 = {{4'h0, 9}};", true},
       {"      bins b3 = {[0:{4'h0, 9}]};", true},
       {"      bins b4 = {[0:3]} with (item < {4'h1, 9});", true},
       {"      bins b5 = {[0:3]} iff (a == {4'h1, 9});", true},
       {"      bins b6 = {[0:3]} iff (a == {4'h1, 9'd9});", false},
       {"    }", false},
       {"    c2: coverpoint a iff (a == {4'h1, 9});", true},
       {"    c3: coverpoint a iff (a == {4'h1, 9'd9});", false},
       {"  endgroup", false},
       {"  covergroup g2 with function sample(logic [12:0] s = {4'h1, 9});",
        true},
       {"    c4: coverpoint s;", false},
       {"  endgroup", false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedConstantReportedInTransitionsAndCrosses) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  logic [12:0] a;\n"
      "  covergroup g;\n"
      "    ca: coverpoint a[1:0] {\n",
      {{"      bins t1 = ({4'h0, 1} => 2);", true},
       {"      bins t2 = (1 [* {4'h0, 2}]);", true},
       {"      bins t3 = (1 [* 2:{4'h0, 3}]);", true},
       {"      bins t4 = (1 => 2);", false},
       {"    }", false},
       {"    cb: coverpoint a[3:2];", false},
       {"    X: cross ca, cb iff (a == {4'h1, 9}) {", true},
       {"      option.weight = $countones({4'h1, 9});", true},
       {"      bins s1 = binsof(ca) intersect {{4'h0, 1}};", true},
       {"      bins s2 = binsof(ca) with (ca < {4'h1, 9});", true},
       {"      bins s3 = mk() matches {4'h0, 1};", true},
       {"      bins s4 = binsof(ca) iff (a == {4'h1, 9});", true},
       {"      bins s5 = mk2($countones({4'h1, 9}));", true},
       {"      bins s6 = binsof(ca) intersect {0} && binsof(cb) intersect "
        "{{4'h0, 1}};",
        true},
       {"      bins s7 = binsof(ca) intersect {0} iff (a == {4'h1, 9'd9});",
        false},
       {"      function CrossQueueType mk(); mk.push_back('{1, 1}); "
        "endfunction",
        false},
       {"      function CrossQueueType mk2(int v); int k; "
        "k = $countones({4'h1, 9}); mk2.push_back('{1, 1}); endfunction",
        true},
       {"    }", false},
       {"  endgroup", false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedConstantReportedInSpecifyBlocks) {
  ExpectReportedOnlyOnMarkedLines(
      "module s(input a, input c, input [1:0] b, input clk, input d,\n"
      "         output q, output w, output [1:0] r);\n"
      "  reg n;\n",
      {{"  specparam PATHPULSE$ = (1, {4'h0, 2});", true},
       {"  specparam m1 = {4'h1, 9};", true},
       {"  specify", false},
       {"    pulsestyle_onevent r[{1'b0, 0}];", true},
       {"    pulsestyle_ondetect r[{1'b0, 1'b1}];", false},
       {"    specparam s1 = {4'h1, 9};", true},
       {"    specparam s2 = {4'h1, 9'd9};", false},
       {"    specparam [{4'h0, 7}:0] s3 = 1;", true},
       {"    specparam [7:{4'h0, 0}] s4 = 1;", true},
       {"    specparam PATHPULSE$a$q = ({4'h0, 1}, 2);", true},
       {"    specparam PATHPULSE$c$q = (1, {4'h0, 2});", true},
       {"    (a => q) = {4'h0, 1};", true},
       {"    (a => w) = {4'h0, 4'd1};", false},
       {"    (b[{1'b0, 0}] => q) = 1;", true},
       {"    (a => r[{1'b0, 0}]) = 1;", true},
       {"    if ({a, 1}) (c => q) = 1;", true},
       {"    if ({a, 1'b1}) (c => w) = 1;", false},
       {"    (posedge clk => (q : {a, 1})) = 1;", true},
       {"    $setup(d, posedge clk, {4'h0, 1});", true},
       {"    $setup(d, posedge clk, {4'h0, 4'd1});", false},
       {"    $hold(posedge clk &&& {a, 1}, d, 1);", true},
       {"    $hold(posedge clk, d &&& {a, 1}, 1);", true},
       {"    $hold(posedge b[{1'b0, 0}], d, 1);", true},
       {"    $hold(posedge clk, b[{1'b0, 0}], 1);", true},
       {"    $setuphold(posedge clk, d, 1, 1, n, {a, 1});", true},
       {"    $setuphold(posedge clk, d, 1, 1, n, , {a, 1});", true},
       {"    $setuphold(posedge clk, d, 1, 1, n, , , dclk[{1'b0, 0}]);", true},
       {"    $setuphold(posedge clk, d, 1, 1, n, , , , dd[{1'b0, 0}]);", true},
       {"    $timeskew(posedge clk, negedge d, 1, n, {1'b0, 0});", true},
       {"    $timeskew(posedge clk, negedge d, 1, n, , {1'b0, 0});", true},
       {"  endspecify", false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedConstantReportedInConstraints) {
  ExpectReportedOnlyOnMarkedLines(
      "class U;\n"
      "  rand bit [12:0] x;\n"
      "  constraint p;\n"
      "endclass\n",
      {{"constraint U::p { x == {4'h1, 9}; }", true},
       {"package pk;", false},
       {"  class P;", false},
       {"    rand bit [12:0] x;", false},
       {"    constraint p;", false},
       {"  endclass", false},
       {"  constraint P::p { x == {4'h1, 9}; }", true},
       {"endpackage", false},
       {"module m;", false},
       {"  class K;", false},
       {"    rand bit [12:0] x;", false},
       {"    rand byte a [4];", false},
       {"    rand byte b;", false},
       {"    constraint c1 { x == {4'h1, 9}; }", true},
       {"    constraint c2 { x == {4'h1, 9'd9}; }", false},
       {"    constraint c3 { soft x == {4'h1, 9}; }", true},
       {"    constraint c4 { x dist {[0:{4'h0, 3}] := 1}; }", true},
       {"    constraint c5 { x dist {{4'h0, 5} :/ 2}; }", true},
       {"    constraint c6 { x dist {[9 +/- {4'h0, 1}] :/ 1}; }", true},
       {"    constraint c7 { x dist {1 := $countones({4'h1, 9})}; }", true},
       {"    constraint c8 { unique {a[{2'b0, 1}], b}; }", true},
       {"    constraint c9 { (x == {4'h1, 9}) -> b == 0; }", true},
       {"    constraint c10 { b == 0 -> x == {4'h1, 9}; }", true},
       {"    constraint c11 { if (x == {4'h1, 9}) b == 0; }", true},
       {"    constraint c12 { if (b == 0) b == 1; else x == {4'h1, 9}; }",
        true},
       {"    constraint c13 { foreach (a[i]) a[i] == {4'h0, 1}; }", true},
       {"    constraint p;", false},
       {"  endclass", false},
       {"  constraint K::p { x == {4'h1, 9}; }", true},
       {"  if (1) begin : g", false},
       {"    class G;", false},
       {"      rand bit [12:0] x;", false},
       {"      constraint p;", false},
       {"    endclass", false},
       {"    constraint G::p { x == {4'h1, 9}; }", true},
       {"  end", false},
       {"  K k = new;", false},
       {"  bit [12:0] v;", false},
       {"  initial begin", false},
       {"    void'(k.randomize() with { x == {4'h1, 9}; });", true},
       {"    void'(k.randomize() with { x == {4'h1, 9'd9}; });", false},
       {"    void'(std::randomize(v) with { v == {4'h1, 9}; });", true},
       {"  end", false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedConstantReportedInBlockDeclarations) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  logic [12:0] a;\n",
      {{"  initial begin", false},
       {"    let f = {4'h1, 9};", true},
       {"    let f2(v = {4'h1, 9}) = a == v;", true},
       {"    let g = {4'h1, 9'd9};", false},
       {"    localparam logic [12:0] P = {4'h1, 9};", true},
       {"    a = P;", false},
       {"  end", false},
       {"  function automatic logic [12:0] h();", false},
       {"    let k = {4'h1, 9};", true},
       {"    return 13'd0;", false},
       {"  endfunction", false},
       {"  initial fork", false},
       {"    let j = {4'h1, 9};", true},
       {"  join", false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedInForceAndProceduralAssign) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  logic [12:0] a;\n"
      "  logic [12:0] c;\n",
      {{"  initial begin", false},
       {"    force a = {4'h1, 9};", true},
       {"    force a = {4'h1, 9'd9};", false},
       {"    assign c = {4'h1, 9};", true},
       {"    assign c = {4'h1, 9'd9};", false},
       {"  end", false}},
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedItemsPassToAFormalOfAnArrayTypedefOnly) {
  ExpectReportedOnlyOnMarkedLines(
      "module m;\n"
      "  typedef int a2_t [2];\n"
      "  typedef logic [12:0] v_t;\n"
      "  function automatic int f(a2_t a); return a[0] + a[1]; endfunction\n"
      "  function automatic int g(v_t v); return v; endfunction\n"
      "  int r;\n",
      {{"  initial r = f({1, 2});", false},
       {"  initial r = g({4'h1, 9});", true}},
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     UnsizedItemsPassToAPackageFormalOfAnImportedArrayTypedefOnly) {
  ExpectReportedOnlyOnMarkedLines(
      "package p;\n"
      "  typedef int a2_t [2];\n"
      "  typedef logic [12:0] v_t;\n"
      "endpackage\n"
      "package q;\n"
      "  import p::*;\n"
      "  function automatic int f(a2_t a); return a[0] + a[1]; endfunction\n"
      "  function automatic int g(v_t v); return v; endfunction\n"
      "endpackage\n"
      "module m;\n"
      "  int r;\n",
      {{"  initial r = q::f({1, 2});", false},
       {"  initial r = q::g({4'h1, 9});", true}},
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedInStructureMemberDefaults) {
  ExpectReportedOnlyOnMarkedLines(
      "typedef struct {\n",
      {{"  logic [12:0] a = {4'h1, 9};", true},
       {"  logic [12:0] b = {4'h1, 9'd9};", false},
       {"  int c [2] = {1, 2};", false},
       {"  struct { logic [12:0] d = {4'h1, 9}; } n;", true},
       {"} ut;", false},
       {"package pk;", false},
       {"  typedef struct { logic [12:0] e = {4'h1, 9}; } pt;", true},
       {"endpackage", false},
       {"module m(input struct { logic [12:0] f = {4'h1, 9}; } i);", true},
       {"  struct { logic [12:0] g = {4'h1, 9}; } v1, v2;", true},
       {"  typedef struct { logic [12:0] h = {4'h1, 9}; } mt;", true},
       {"  class C;", false},
       {"    struct { logic [12:0] k = {4'h1, 9}; } p;", true},
       {"    typedef struct { logic [12:0] q = {4'h1, 9}; } ct;", true},
       {"  endclass", false},
       {"  function automatic void fa(struct { logic [12:0] r = {4'h1, 9}; } "
        "x);",
        true},
       {"  endfunction", false},
       {"  function automatic struct { logic [12:0] u = {4'h1, 9}; } fr();",
        true},
       {"  endfunction", false},
       {"  initial begin", false},
       {"    automatic struct { logic [12:0] w = {4'h1, 9}; } bw;", true},
       {"    typedef struct { logic [12:0] y = {4'h1, 9}; } bt;", true},
       {"  end", false}},
      "endmodule\n");
}

}  // namespace
