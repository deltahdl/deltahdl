#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_captured_output.h"
#include "helpers_virtual_interface.h"

using namespace delta;

namespace {

constexpr char kCursor[] = R"sv(
  typedef struct { int n; } slot_t;
  class cursor;
    int n = 1;
    virtual bus held[4];
    function int next(); n++; return n; endfunction
    function int peek(bit go); return go && held[n].x; endfunction
    function int step(bit go); return go && held[next].x; endfunction
  endclass
  virtual bus va[4], vq[$];
  slot_t at = '{n: 1};
  cursor cur = new;
  int i = 0, k;
  function automatic int step(); i++; return i; endfunction)sv";

TEST(VirtualInterfaceSim, ASkippedOperandsIndexChangesNothing) {
  for (std::string_view index :
       {"i++", "i--", "++i", "--i", "step()", "(i = 2)", "(i += 2)",
        "1 + step()", "cur.next()", "cur.next"}) {
    SCOPED_TRACE(index);
    SimFixture f;
    EXPECT_EQ(RunStatements(kCursor,
                            std::format(R"sv(
    foreach (va[n]) va[n] = b;
    b.x = 1; b.st.a = 1;
    k = 0 && va[{0}].x; k += 1 || va[{0}].st.a; k += 1 ? 2 : va[{0}].x;
    $display("%0d %0d %0d", k, i, cur.n);)sv",
                                        index),
                            f),
              "3 0 1\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VirtualInterfaceSim, AnOperandNotSkippedEvaluatesItsIndexOnce) {
  struct Indexed {
    std::string_view index;
    std::string_view shown;
  };
  for (const auto& [index, shown] :
       {Indexed{.index = "i++", .shown = "1 2 1\n"},
        Indexed{.index = "++i", .shown = "1 2 1\n"},
        Indexed{.index = "i--", .shown = "1 0 1\n"},
        Indexed{.index = "--i", .shown = "1 0 1\n"},
        Indexed{.index = "step()", .shown = "1 2 1\n"},
        Indexed{.index = "(i = 3)", .shown = "1 3 1\n"},
        Indexed{.index = "(i += 2)", .shown = "1 3 1\n"},
        Indexed{.index = "cur.next()", .shown = "1 1 2\n"},
        Indexed{.index = "cur.next", .shown = "1 1 2\n"}}) {
    SCOPED_TRACE(index);
    SimFixture f;
    EXPECT_EQ(RunStatements(kCursor,
                            std::format(R"sv(
    foreach (va[n]) va[n] = b;
    b.x = 1; i = 1;
    k = 1 && va[{}].x; $display("%0d %0d %0d", k, i, cur.n);)sv",
                                        index),
                            f),
              shown);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VirtualInterfaceSim, AnOperandNotSkippedReadsTheElementItsIndexNames) {
  for (std::string_view element :
       {"va[1]", "va[i]", "va[i + 1 - 1]", "va[-i + 2]", "va[at.n]",
        "va[cur.n]", "va[top.i]", "va[b2.s.w]", "va[$countones(2)]", "vq[$]",
        "vq[$ - 0]"}) {
    SCOPED_TRACE(element);
    SimFixture f;
    EXPECT_EQ(RunStatements(kCursor,
                            std::format(R"sv(
    va[1] = b; vq = '{{b2, b}}; b2.s.w = 1; i = 1; b.x = 7; b.st.a = 8;
    k = i ? {0}.x : 1; $display("%0d %0d", k, 1 && {0}.st.a == 8);)sv",
                                        element),
                            f),
              "7 1\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VirtualInterfaceSim, AMethodsSkippedOperandIndexesWithItsMembers) {
  SimFixture f;
  EXPECT_EQ(RunStatements(kCursor, R"sv(
    cur.held[1] = b; cur.held[2] = b2; b.x = 1; b2.x = 0;
    $display("%0d %0d %0d", cur.peek(0), cur.peek(1), cur.n);
    $display("%0d %0d", cur.step(0), cur.n);
    $display("%0d", cur.step(1)); $display("%0d", cur.n);)sv",
                          f),
            "0 1 1\n0 1\n0\n2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VirtualInterfaceSim, AnOperandKeepsItsWidthWhileItsIndexWaits) {
  SimFixture f;
  EXPECT_EQ(RunStatements("virtual bus va[2]; int i = 0; logic [3:0] n;\n"
                          "  logic [7:0] y;",
                          R"sv(
    va[0] = b; va[1] = b; n = 4'hf;
    y = 1 ? n + 1 : va[i].vec; $display("%h %0d", y, i);
    y = 1 ? n + 1 : va[i++].vec; $display("%h %0d", y, i);)sv",
                          f),
            "10 0\n10 0\n");
}

TEST(VirtualInterfaceSim, AnOperandWithinASkippedOneIsReached) {
  SimFixture f;
  EXPECT_EQ(RunStatements("int k; class holder; virtual bus vif; endclass\n"
                          "  holder none;",
                          R"sv(
    v.st.a = 3; v.x = 4;
    $display("%0d", 1 && (1 && v.st.a == 3));
    k = 1 ? (0 ? 1 : v.st.a) : v.x; $display("%0d", k);
    k = 0 && (1 || w.st.a); $display("%0d", k);
    k = 0 && none.vif.x; $display("%0d", k);)sv",
                          f),
            "1\n3\n0\n0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VirtualInterfaceSim, APredicatesLaterClauseIsSkippedOrReached) {
  SimFixture f;
  EXPECT_EQ(RunStatements("int k;", R"sv(
    v.x = 1; v.st.a = 2;
    if (w != null &&& w.x) $display("null"); else $display("skipped");
    if (v != null &&& v.x) $display("reached");
    k = w != null &&& w.st.a ? 1 : 2; $display("%0d", k);
    k = v != null &&& v.st.a ? 1 : 2; $display("%0d", k);)sv",
                          f),
            "skipped\nreached\n2\n1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VirtualInterfaceSim, AnArgumentThatOnlyGivesItsTypeIsNotEvaluated) {
  SimFixture f;
  EXPECT_EQ(RunStatements("logic [7:0] own; int i = 0; virtual bus va[2];",
                          R"sv(
    va[0] = b;
    $display("%0d %0d", $bits(v.vec), $bits(v.st));
    $display("%0d %0d", $typename(v.vec) == $typename(own),
             $typename(v.x) == "int");
    $display("%0d %0d", $bits(va[i].vec), $typename(va[i].x) == "int");
    void'($typename(va[i++].x)); $display("%0d", i);)sv",
                          f),
            "8 64\n1 1\n8 1\n0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VirtualInterfaceSim, PostponedFileOutputReadsAComponentsPart) {
  SimFixture f;
  CaptureStdout();
  RunStatements("", R"sv(
    v.st.a = 1; $fstrobe(1, "s %0d", v.st.a); v.st.a = 2;
    #1 $fmonitor(1, "m %0d %0d", v.st.a, v.st.b);
    #1 v.st.a = 3; #1 b.st.b = 4; #1;)sv",
                f);
  EXPECT_EQ(GetCapturedStdout(), "s 2\nm 2 0\nm 3 0\nm 3 4\n");
}

TEST(VirtualInterfaceSim, ADeferredReportKeepsTheComponentsValue) {
  SimFixture f;
  EXPECT_EQ(RunStatements("", R"sv(
    v.st.a = 3; assert #0 (0) else $display("observed %0d", v.st.a);
    v.st.a = 4; assert final (0) else $display("final %0d", v.st.a);
    v.st.a = 5; v = b2; #1 $display("%0d %0d", b.st.a, v.st.a);)sv",
                          f),
            "observed 3\nfinal 4\n5 0\n");
}

TEST(VirtualInterfaceSim, AnExpectStatementIsClockedThroughTheHandle) {
  SimFixture f;
  EXPECT_EQ(RunStatements("", R"sv(
    fork
      begin
        expect (@(posedge v.clk) v.st.a == 3) $display("held %0t", $time);
        else $display("missed %0t", $time);
        expect (@(posedge v.clk) v.st.a == 4) $display("held %0t", $time);
        else $display("missed %0t", $time);
      end
      begin
        #1 b.st.a = 3; b2.clk = 1; #1 b.clk = 1; #1 b.clk = 0; #1 b.clk = 1;
      end
    join)sv",
                          f),
            "held 2\nmissed 4\n");
}

TEST(VirtualInterfaceSim, AForceFollowsTheComponentOfTheInstanceHeld) {
  struct Forced {
    std::string_view word;
    std::string_view target;
  };
  for (const auto& [word, target] : {Forced{.word = "force", .target = "k"},
                                     Forced{.word = "assign", .target = "k"},
                                     Forced{.word = "force", .target = "n"}}) {
    SCOPED_TRACE(std::format("{} {}", word, target));
    SimFixture f;
    EXPECT_EQ(RunStatements("int k; wire [31:0] n;",
                            std::format(R"sv(
    v.st.a = 3; {0} {1} = v.st.a + v.arr[1]; #1 $display("%0d", {1});
    b.arr[1] = 4; #1 $display("%0d", {1}); b.st.a = 5; #1 $display("%0d", {1});
    b2.st.a = 20; v = b2; #1 $display("%0d", {1});
    b2.arr[1] = 1; #1 $display("%0d", {1}); b.st.a = 9; #1 $display("%0d", {1});
    v = b; #1 $display("%0d", {1}); b.arr[1] = 2; #1 $display("%0d", {1});)sv",
                                        word, target),
                            f),
              "3\n7\n9\n20\n21\n21\n13\n11\n");
  }
}

TEST(VirtualInterfaceSim, AFunctionsUseOfANullHandleIsOneFatalError) {
  ExpectNullReference("function automatic void put(); w.st.a = 1; endfunction",
                      "put();", "w.st.a");
  ExpectNullReference(
      "int k; function automatic int got(); return w.st.a; endfunction",
      "k = got();", "w.st.a");
}

TEST(VirtualInterfaceSim, AComponentStandsBesideATimeLiteral) {
  SimFixture f;
  EXPECT_EQ(RunStatements("real r;", R"sv(
    v.x = 3; r = 2ns / 1ns * v.x; $display("%0g", r);)sv",
                          f),
            "6\n");
}

TEST(VirtualInterfaceSim, AnArrayOfQueuesHoldsTheHandles) {
  SimFixture f;
  EXPECT_EQ(RunStatements("virtual bus grid[2][$];", R"sv(
    grid[1].push_back(b2); grid[1].push_back(b);
    $display("%0d %0d", grid[0].size(), grid[1].size());
    grid[1][1].st.a = 5; grid[1][0].x = 6;
    $display("%0d %0d %0d", b.st.a, b2.x, grid[1][1].st.a);)sv",
                          f),
            "0 2\n5 6 5\n");
}

TEST(VirtualInterfaceSim, AnObjectInAnArrayFormalHoldsTheHandle) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  class holder; virtual bus vif; int n = 2; endclass
  holder held[string];
  function automatic int sum(holder h[string]);
    return h["k"].vif.st.a + h["k"].n;
  endfunction)sv",
                          R"sv(
    held["k"] = new; held["k"].vif = b; b.st.a = 4;
    $display("%0d", sum(held));)sv",
                          f),
            "6\n");
}

constexpr char kPortsAndBlocks[] = R"sv(
interface ported(input logic [7:0] pa[2]);
  for (genvar g = 0; g < 2; g++) begin : gen int n; end
endinterface
module top;
  class holder; virtual ported vif; endclass
  holder h = new;
  logic [7:0] driven[2] = '{3, 4}, copy[2];
  int k = 1;
  ported p(driven);
  virtual ported v = p;
  initial begin
    h.vif = p;
    #1 $display("%0d %0d %0d", v.pa[0], v.pa[k], h.vif.pa.sum());
    $display("%0d", $bits(h.vif.pa.sum()));
    copy = v.pa; $display("%0d %0d", copy[0], copy[1]);
    driven[1] = 6; #1 $display("%0d", v.pa[1]);
    v.gen[1].n = 7; v.gen[0].n <= 8; #1;
    $display("%0d %0d %0d", p.gen[0].n, p.gen[1].n, v.gen[1].n + v.gen[0].n);
  end
endmodule
)sv";

TEST(VirtualInterfaceSim, AnArrayPortAndAGenerateBlockAreReached) {
  SimFixture f;
  EXPECT_EQ(RunCapture(kPortsAndBlocks, f), "3 4 7\n8\n3 4\n6\n8 7 15\n");
}

}  // namespace
