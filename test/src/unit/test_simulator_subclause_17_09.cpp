#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_severity_reports.h"

using namespace delta;

namespace {

size_t Occurrences(const std::string& text, std::string_view needle) {
  size_t count = 0;
  for (size_t at = text.find(needle); at != std::string::npos;
       at = text.find(needle, at + needle.size())) {
    ++count;
  }
  return count;
}

constexpr std::string_view kStimulus =
    "  logic clk = 0, rst = 0, s = 0, e = 0, t = 1;\n"
    "  always #5 clk = ~clk;\n"
    "  default clocking @(posedge clk); endclocking\n"
    "  default disable iff rst;\n"
    "  initial begin\n"
    "    #10 s = 1; #10 s = 0;\n"
    "    #20 e = 1; #10 e = 0;\n"
    "    #20 s = 1; #10 s = 0;\n"
    "    #10 t = 0;\n"
    "    #10 e = 1; #10 e = 0;\n"
    "    #20 $finish;\n"
    "  end\n";

TEST(ComplexChecker, ABooleanWindowCheckerRunsAsTheClauseDescribes) {
  SimFixture f;
  ReportedRun run = RunReported(
      "typedef enum { lvl_none, lvl_all } cov_lvl_t;\n"
      "checker window_bool(logic cond, untyped open_ev, untyped close_ev,\n"
      "                    event ck = $inferred_clock,\n"
      "                    logic rs = $inferred_disable,\n"
      "                    string msg = \"window broken\",\n"
      "                    cov_lvl_t lvl = lvl_all);\n"
      "  default clocking @ck; endclocking\n"
      "  default disable iff rs;\n"
      "  bit open = 1'b0, next_open = 1'b1;\n"
      "  always_comb begin\n"
      "    if (rs || open && close_ev) next_open = 1'b0;\n"
      "    else if (!open && open_ev) next_open = 1'b1;\n"
      "    else next_open = open;\n"
      "  end\n"
      "  always_ff @ck open <= next_open;\n"
      "  property p_win;\n"
      "    open_ev && !open |=> cond[+] ##0 close_ev;\n"
      "  endproperty\n"
      "  a_win: assert property (p_win) else $error(msg);\n"
      "  generate if (lvl != lvl_none) begin : cov\n"
      "    c_open: cover property (open_ev && !open) $display(\"opened\");\n"
      "    c_win: cover property (open_ev && !open\n"
      "      ##1 (!close_ev && open) [*] ##1 close_ev && open)\n"
      "      $display(\"spanned\");\n"
      "  end endgenerate\n"
      "endchecker\n"
      "module top;\n" +
          std::string(kStimulus) +
          "  window_bool w(t, s, e);\n"
          "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(Occurrences(run.out, "opened"), 2u);
  EXPECT_EQ(Occurrences(run.out, "spanned"), 2u);
  ASSERT_FALSE(run.reports.empty());
  EXPECT_EQ(run.reports.back().message, "window broken");
  EXPECT_EQ(run.reports.back().time, 95u);
}

TEST(ComplexChecker, ASequenceWindowCheckerRunsAsTheClauseDescribes) {
  SimFixture f;
  ReportedRun run = RunReported(
      "typedef enum { lvl_none, lvl_all } cov_lvl_t;\n"
      "checker window_seq(logic cond, sequence open_ev, sequence close_ev,\n"
      "                   event ck = $inferred_clock,\n"
      "                   logic rs = $inferred_disable,\n"
      "                   string msg = \"window broken\",\n"
      "                   cov_lvl_t lvl = lvl_all);\n"
      "  default clocking @ck; endclocking\n"
      "  default disable iff rs;\n"
      "  bit open = 0;\n"
      "  let opening = open_ev.triggered;\n"
      "  let closing = close_ev.triggered;\n"
      "  function bit next_open(bit cur);\n"
      "    if (rs || cur && closing) return 1'b0;\n"
      "    if (!cur && opening) return 1'b1;\n"
      "    return cur;\n"
      "  endfunction\n"
      "  always_ff @ck open <= next_open(open);\n"
      "  property p_win;\n"
      "    opening && !open |=> cond[+] ##0 closing;\n"
      "  endproperty\n"
      "  a_win: assert property (p_win) else $error(msg);\n"
      "  generate if (lvl != lvl_none) begin : cov\n"
      "    c_open: cover property (opening && !open) $display(\"opened\");\n"
      "    c_win: cover property (opening && !open\n"
      "      ##1 (!closing && open) [*] ##1 closing && open)\n"
      "      $display(\"spanned\");\n"
      "  end endgenerate\n"
      "endchecker\n"
      "module top;\n" +
          std::string(kStimulus) +
          "  sequence s_open; @(posedge clk) s; endsequence\n"
          "  sequence s_close; @(posedge clk) e; endsequence\n"
          "  window_seq w(t, s_open, s_close);\n"
          "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(Occurrences(run.out, "opened"), 2u);
  EXPECT_EQ(Occurrences(run.out, "spanned"), 2u);
  ASSERT_FALSE(run.reports.empty());
  EXPECT_EQ(run.reports.back().message, "window broken");
  EXPECT_EQ(run.reports.back().time, 95u);
}

}  // namespace
