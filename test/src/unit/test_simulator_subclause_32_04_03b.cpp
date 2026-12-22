#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_sdf_instance_pair.h"
#include "helpers_sdf_primitive_drivers.h"
#include "simulator/specify_path_delay.h"

using namespace delta;

namespace {

std::string AbsoluteLabel(const std::string& values) {
  return "(LABEL (ABSOLUTE " + values + "))";
}

std::string IncrementLabel(const std::string& values) {
  return "(LABEL (INCREMENT " + values + "))";
}

const char* const kCellTimedByASpecparam =
    "  specparam tp = 4;\n"
    "  specparam tq = tp * 2;\n"
    "  buf #(tp) g1(z, b);\n"
    "  buf #3 g2(y, b);\n"
    "  specify\n"
    "    (a => y) = tq;\n"
    "    (b => y) = 3;\n"
    "    $setup(b, posedge clk, tp);\n"
    "    $setup(a, posedge clk, 5);\n"
    "  endspecify\n";

void ExpectGateDelays(SdfInstancePair& run, uint64_t in_u, uint64_t in_v) {
  run.Annotate("u.", IncrementDelays("(DEVICE z (0))"));
  run.Annotate("v.", IncrementDelays("(DEVICE z (0))"));
  const PrimitiveDriver* of_u = DriverFound(*run.mgr, "u.", "z");
  const PrimitiveDriver* of_v = DriverFound(*run.mgr, "v.", "z");
  ASSERT_NE(of_u, nullptr);
  ASSERT_NE(of_v, nullptr);
  EXPECT_EQ(of_u->delays[kRiseSlot], in_u);
  EXPECT_EQ(of_v->delays[kRiseSlot], in_v);
}

TEST(SdfLabelOfOneInstance, OnlyThatInstancesExpressionsAreReevaluated) {
  SdfInstancePair run(kCellTimedByASpecparam);
  ASSERT_TRUE(run.Built());
  run.Annotate("v.", AbsoluteLabel("(tp 11)"));

  EXPECT_TRUE(run.warnings.empty());
  EXPECT_EQ(run.Rises("v."), "22 3 ");
  EXPECT_EQ(run.Rises("u."), "8 3 ");
  EXPECT_EQ(run.CheckLimits("v."), "11 5 ");
  EXPECT_EQ(run.CheckLimits("u."), "4 5 ");
  ExpectGateDelays(run, 4, 11);
}

struct ReadingExpression {
  const char* text;
  const char* before;
  const char* after;
};

constexpr ReadingExpression kReadingExpressions[] = {
    {"int'(tp)", "3 ", "9 "},
    {"$clog2(tp)", "2 ", "4 "},
    {"twice(tp)", "6 ", "18 "},
    {"~(~tp)", "3 ", "9 "},
    {"tp > 5 ? 20 : 21", "21 ", "20 "},
    {"1:tp:90", "3 ", "9 "},
    {"tp[4:1]", "1 ", "4 "},
    {"{tp, 1'b1}", "7 ", "19 "},
    {"{2{tp}}", "771 ", "2313 "},
};

TEST(SdfLabelReevaluation, EveryFormThatHoldsTheSpecparamIsReevaluated) {
  for (const ReadingExpression& reading : kReadingExpressions) {
    SCOPED_TRACE(reading.text);
    SdfInstancePair run(
        "  function automatic integer twice(input integer v);\n"
        "    twice = 2 * v;\n"
        "  endfunction\n"
        "  specparam [7:0] tp = 3;\n"
        "  specparam ts = " +
        std::string(reading.text) +
        ";\n"
        "  specify\n"
        "    (a => y) = ts;\n"
        "  endspecify\n");
    ASSERT_TRUE(run.Built());
    EXPECT_EQ(run.Rises("v."), reading.before);
    run.Annotate("v.", AbsoluteLabel("(tp 9)"));
    EXPECT_EQ(run.Rises("v."), reading.after);
    EXPECT_EQ(run.Rises("u."), reading.before);
  }
}

TEST(SdfLabelReevaluation, AFormHoldingAnotherSpecparamKeepsItsAnnotation) {
  SdfInstancePair run(
      "  specparam tp = 3;\n"
      "  specparam other = 5;\n"
      "  specparam ts = int'(other);\n"
      "  specify\n"
      "    (a => y) = ts;\n"
      "    (a => z) = tp;\n"
      "  endspecify\n");
  ASSERT_TRUE(run.Built());
  run.Annotate("v.", AbsoluteDelays("(IOPATH a y (55)) (IOPATH a z (66))"));
  run.Annotate("v.", AbsoluteLabel("(tp 9)"));
  EXPECT_EQ(run.Rises("v."), "55 9 ");
}

const char* const kCellTimedByARealSpecparam =
    "  specparam r = 1.5;\n"
    "  specparam s = r * 2;\n"
    "  specparam [7:0] n = r * 2;\n"
    "  specify\n"
    "    (a => y) = 10 * r;\n"
    "    (b => y) = 10 * s;\n"
    "    (a => z) = 10 * n;\n"
    "  endspecify\n";

TEST(SdfLabelReevaluation, ARealLabelReachesRealAndIntegerSpecparams) {
  SdfInstancePair run(kCellTimedByARealSpecparam);
  ASSERT_TRUE(run.Built());
  EXPECT_EQ(run.Rises("v."), "15 30 30 ");
  run.Annotate("v.", AbsoluteLabel("(r 3.3)"));
  EXPECT_EQ(run.Rises("v."), "33 66 70 ");
  EXPECT_EQ(run.Rises("u."), "15 30 30 ");
}

TEST(SdfLabelReevaluation, AnIncrementAddsToTheDeclaredRealValue) {
  SdfInstancePair run(kCellTimedByARealSpecparam);
  ASSERT_TRUE(run.Built());
  run.Annotate("v.", IncrementLabel("(r 1.2)"));
  EXPECT_EQ(run.Rises("v."), "27 54 50 ");
}

TEST(SdfLabelOfAPulseControlSpecparam, WarnsAndTheNextLabelLands) {
  for (const char* name : {"PATHPULSE$", "PATHPULSE$a$y"}) {
    SCOPED_TRACE(name);
    SdfInstancePair run(
        "  specparam tp = 20;\n"
        "  specify\n"
        "    (a => y) = tp;\n"
        "    specparam PATHPULSE$ = (3, 12);\n"
        "    specparam PATHPULSE$a$y = (4, 6);\n"
        "  endspecify\n");
    ASSERT_TRUE(run.Built());
    run.Annotate("v.", AbsoluteLabel("(" + std::string(name) + " 2) (tp 30)"));
    ASSERT_EQ(run.warnings.size(), 1u);
    EXPECT_NE(run.warnings[0].find("LABEL " + std::string(name)),
              std::string::npos)
        << run.warnings[0];
    EXPECT_EQ(run.PulseLimits("v."), "4/6 ");
    EXPECT_EQ(run.Rises("v."), "30 ");
  }
}

}  // namespace
