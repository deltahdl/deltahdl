#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_severity_reports.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

constexpr const char* kThreeTicks =
    "  initial begin\n"
    "    #10 clk = 1;\n"
    "    #5 clk = 0;\n"
    "    a = 1;\n"
    "    #5 clk = 1;\n"
    "    #5 clk = 0;\n"
    "    a = 0;\n"
    "    #5 clk = 1;\n"
    "    #5 clk = 0;\n"
    "  end\n";

std::string Design(const std::string& statement) {
  return "module m;\n"
         "  logic clk = 0;\n"
         "  logic a = 0;\n"
         "  int hits = 0;\n"
         "  int misses = 0;\n" +
         statement + kThreeTicks + "endmodule\n";
}

TEST(NeutralSatisfactionAtARun, AnAssumeIsJudgedAsTheAssertWithItsBody) {
  SimFixture f;
  auto* hits = RunAndFindVar(
      Design("  assume property (@(posedge clk) a) hits = hits + 1;\n"
             "  else misses = misses + 1;\n"),
      f, "hits");
  ASSERT_NE(hits, nullptr);
  EXPECT_EQ(hits->value.ToUint64(), 1u);
  auto* misses = f.ctx.FindVariable("misses");
  ASSERT_NE(misses, nullptr);
  EXPECT_EQ(misses->value.ToUint64(), 2u);
}

TEST(NeutralSatisfactionAtARun, AnAssumeWithoutActionsReportsAsAnAssert) {
  EXPECT_EQ(ReportedMessages(Design("  assume property (@(posedge clk) a);\n")),
            "ERROR: Assertion failed.\nERROR: Assertion failed.\n");
}

TEST(NeutralSatisfactionAtARun, ACoverPassesAtTheTicksItsBodyHolds) {
  SimFixture f;
  auto* hits = RunAndFindVar(
      Design("  cover property (@(posedge clk) a) hits = hits + 1;\n"), f,
      "hits");
  ASSERT_NE(hits, nullptr);
  EXPECT_EQ(hits->value.ToUint64(), 1u);
}

TEST(NeutralSatisfactionAtARun, ACoverReportsNothingWhereItsBodyDoesNotHold) {
  EXPECT_EQ(ReportedMessages(Design("  cover property (@(posedge clk) a);\n")),
            "");
}

TEST(NeutralSatisfactionAtARun, ACoverIsJudgedOnTheSampledWord) {
  SimFixture f;
  auto* hits = RunAndFindVar(
      "module m;\n"
      "  logic clk = 0;\n"
      "  logic a = 0;\n"
      "  int hits = 0;\n"
      "  cover property (@(posedge clk) a) hits = hits + 1;\n"
      "  initial begin\n"
      "    #5 a = 1;\n"
      "    clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "hits");
  ASSERT_NE(hits, nullptr);
  EXPECT_EQ(hits->value.ToUint64(), 0u);
}

struct StatementVerdicts {
  const char* statement;
  uint64_t hits;
  uint64_t misses;
};

void ExpectVerdicts(const std::vector<StatementVerdicts>& rows) {
  for (const StatementVerdicts& row : rows) {
    SCOPED_TRACE(row.statement);
    SimFixture f;
    auto* hits = RunAndFindVar(
        std::string("module m;\n"
                    "  logic clk = 0, a = 1, en = 0, on = 1, off = 0;\n"
                    "  int tick = 0, hits = 0, misses = 0;\n"
                    "  property u; @(posedge clk) a; endproperty\n"
                    "  property g(r);\n"
                    "    @(posedge clk) disable iff (r) !a;\n"
                    "  endproperty\n"
                    "  initial repeat (12) #5 clk = ~clk;\n"
                    "  always @(negedge clk) begin\n"
                    "    tick++;\n"
                    "    a = ~a;\n"
                    "    en = tick == 1 || tick == 2;\n"
                    "  end\n  ") +
            row.statement + "\nendmodule\n",
        f, "hits");
    ASSERT_NE(hits, nullptr);
    EXPECT_EQ(hits->value.ToUint64(), row.hits);
    EXPECT_EQ(f.ctx.FindVariable("misses")->value.ToUint64(), row.misses);
  }
}

TEST(NeutralSatisfactionAtARun, AnEnablingConditionGatesAnAlwaysStatement) {
  ExpectVerdicts({
      {"always @(posedge clk) if (en) assert property (a) hits++; "
       "else misses++;",
       1, 1},
      {"always @(posedge clk) if (en) assert property (u) hits++; "
       "else misses++;",
       1, 1},
      {"always @(posedge clk) if (en) assume property (a) hits++; "
       "else misses++;",
       1, 1},
      {"always @(posedge clk) if (en) assume property (u) hits++; "
       "else misses++;",
       1, 1},
      {"always @(posedge clk) if (en) cover property (a) hits++;", 1, 0},
      {"always @(posedge clk) if (en) cover property (u) hits++;", 1, 0},
      {"assert property (@(posedge clk) a) hits++; else misses++;", 3, 3},
      {"cover property (u) hits++;", 3, 0},
  });
}

TEST(NeutralSatisfactionAtARun, AnEnablingConditionGatesAnInitialStatement) {
  ExpectVerdicts({
      {"initial if (on) assert property (@(posedge clk) a) hits++; "
       "else misses++;",
       1, 0},
      {"initial if (off) assert property (@(posedge clk) a) hits++; "
       "else misses++;",
       0, 0},
      {"initial if (on) assert property (@(posedge clk) !a) hits++; "
       "else misses++;",
       0, 1},
      {"initial if (off) assert property (@(posedge clk) !a) hits++; "
       "else misses++;",
       0, 0},
      {"initial if (on) assume property (u) hits++; else misses++;", 1, 0},
      {"initial if (off) assume property (u) hits++; else misses++;", 0, 0},
      {"initial if (on) cover property (@(posedge clk) a) hits++;", 1, 0},
      {"initial if (off) cover property (@(posedge clk) a) hits++;", 0, 0},
      {"initial if (on) cover property (u) hits++;", 1, 0},
      {"initial if (off) cover property (u) hits++;", 0, 0},
  });
}

TEST(NeutralSatisfactionAtARun, ADisabledBodyNeitherFailsAnAssertNorCovers) {
  ExpectVerdicts({
      {"assert property (@(posedge clk) disable iff (on) !a) hits++; "
       "else misses++;",
       0, 0},
      {"assert property (@(posedge clk) disable iff (off) !a) hits++; "
       "else misses++;",
       3, 3},
      {"assert property (g(on)) hits++; else misses++;", 0, 0},
      {"assert property (g(off)) hits++; else misses++;", 3, 3},
      {"initial assert property (@(posedge clk) disable iff (on) !a) hits++; "
       "else misses++;",
       0, 0},
      {"initial assert property (@(posedge clk) disable iff (off) !a) "
       "hits++; else misses++;",
       0, 1},
      {"initial assert property (g(on)) hits++; else misses++;", 0, 0},
      {"initial assert property (g(off)) hits++; else misses++;", 0, 1},
      {"cover property (@(posedge clk) disable iff (on) a) hits++;", 0, 0},
      {"cover property (@(posedge clk) disable iff (off) a) hits++;", 3, 0},
      {"initial cover property (@(posedge clk) disable iff (on) a) hits++;", 0,
       0},
      {"initial cover property (@(posedge clk) disable iff (off) a) hits++;", 1,
       0},
  });
}

}  // namespace
