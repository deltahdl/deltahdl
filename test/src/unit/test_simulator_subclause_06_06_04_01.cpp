#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct JoinedTriregs {
  const char* first;
  const char* second;
  const char* first_value;
  const char* second_value;
  const char* shown;
};

std::string JoinTriregs(const JoinedTriregs& pair) {
  return std::string(
             "module t;\n"
             "  reg a, b, c, d;\n"
             "  trireg (") +
         pair.first + ") p;\n  trireg (" + pair.second +
         ") q;\n"
         "  nmos n1 (p, c, a);\n"
         "  nmos n2 (q, d, a);\n"
         "  tranif1 t1 (p, q, b);\n"
         "  initial begin\n"
         "    b = 0; a = 1; c = " +
         pair.first_value + "; d = " + pair.second_value +
         ";\n"
         "    #10 a = 0;\n"
         "    #10 b = 1;\n"
         "    #1 $display(\"%v %v\", p, q);\n"
         "  end\n"
         "endmodule\n";
}

void ExpectJoinedTriregsShown(const std::vector<JoinedTriregs>& pairs) {
  for (const JoinedTriregs& pair : pairs) {
    SCOPED_TRACE(std::string(pair.first) + " " + pair.first_value + " and " +
                 pair.second + " " + pair.second_value);
    SimFixture f;
    EXPECT_EQ(RunCapture(JoinTriregs(pair), f), pair.shown);
  }
}

TEST(CapacitiveNetwork,
     JoinedTriregsTakeTheLargersChargeWhicheverTerminalItIs) {
  ExpectJoinedTriregsShown({
      {"large", "small", "1", "0", "La1 La1\n"},
      {"small", "large", "0", "1", "La1 La1\n"},
      {"large", "medium", "0", "1", "La0 La0\n"},
      {"medium", "large", "1", "0", "La0 La0\n"},
      {"medium", "small", "1", "0", "Me1 Me1\n"},
      {"small", "medium", "0", "1", "Me1 Me1\n"},
  });
}

TEST(CapacitiveNetwork,
     JoinedEqualTriregsKeepAValueBothHoldAndLoseOneTheyDont) {
  ExpectJoinedTriregsShown({
      {"medium", "medium", "1", "1", "Me1 Me1\n"},
      {"large", "large", "0", "0", "La0 La0\n"},
      {"medium", "medium", "1", "0", "MeX MeX\n"},
      {"small", "small", "0", "1", "SmX SmX\n"},
  });
}

TEST(CapacitiveNetwork, SmallerTriregJoinedThroughASwitchTakesTheLargersValue) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  reg a, b, c, d;\n"
      "  trireg (large) la;\n"
      "  trireg (small) sm;\n"
      "  trireg (medium) me1, me2;\n"
      "  nmos n1 (la, c, a);\n"
      "  tranif1 t1 (la, sm, b);\n"
      "  nmos n2 (me1, d, a);\n"
      "  tranif1 t2 (me1, me2, b);\n"
      "  initial begin\n"
      "    a = 1; b = 1; c = 1; d = 1;\n"
      "    #1 $display(\"%b %b\", la, sm);\n"
      "    #9 b = 0;\n"
      "    #1 $display(\"%b %b\", la, sm);\n"
      "    #9 c = 0;\n"
      "    #1 $display(\"%b %b\", la, sm);\n"
      "    #9 d = 0;\n"
      "    #1 $display(\"%b %b\", la, sm);\n"
      "    #9 a = 0;\n"
      "    #1 $display(\"%b %b\", la, sm);\n"
      "    #9 b = 1;\n"
      "    #1 $display(\"%b %b\", la, sm);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1\n1 1\n0 1\n0 1\n0 1\n0 0\n");
}

TEST(CapacitiveNetwork,
     EqualTriregsJoinedThroughASwitchHoldingDifferentValuesGoToX) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  reg a, b, c, d;\n"
      "  trireg (large) la;\n"
      "  trireg (small) sm;\n"
      "  trireg (medium) me1, me2;\n"
      "  nmos n1 (la, c, a);\n"
      "  tranif1 t1 (la, sm, b);\n"
      "  nmos n2 (me1, d, a);\n"
      "  tranif1 t2 (me1, me2, b);\n"
      "  initial begin\n"
      "    a = 1; b = 1; c = 1; d = 1;\n"
      "    #1 $display(\"%b %b\", me1, me2);\n"
      "    #9 b = 0;\n"
      "    #1 $display(\"%b %b\", me1, me2);\n"
      "    #9 c = 0;\n"
      "    #1 $display(\"%b %b\", me1, me2);\n"
      "    #9 d = 0;\n"
      "    #1 $display(\"%b %b\", me1, me2);\n"
      "    #9 a = 0;\n"
      "    #1 $display(\"%b %b\", me1, me2);\n"
      "    #9 b = 1;\n"
      "    #1 $display(\"%b %b\", me1, me2);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1\n1 1\n1 1\n0 1\n0 1\nx x\n");
}

TEST(CapacitiveNetwork, JoinedTriregsShareTheLargerChargeUntilCutApart) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  wire a;\n"
      "  reg b, c;\n"
      "  trireg (large) la;\n"
      "  trireg (small) sm;\n"
      "  assign (strong0, strong1) a = 1'b1;\n"
      "  tranif1 t1 (a, la, b);\n"
      "  tranif1 t2 (la, sm, c);\n"
      "  initial begin\n"
      "    b = 1; c = 1;\n"
      "    #1 $display(\"%v %v\", la, sm);\n"
      "    #9 b = 0;\n"
      "    #1 $display(\"%v %v\", la, sm);\n"
      "    #9 c = 0;\n"
      "    #1 $display(\"%v %v\", la, sm);\n"
      "    #9 c = 1;\n"
      "    #1 $display(\"%v %v\", la, sm);\n"
      "    #9 c = 0;\n"
      "    #1 $display(\"%v %v\", la, sm);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "St1 St1\nLa1 La1\nLa1 Sm1\nLa1 La1\nLa1 Sm1\n");
}

TEST(CapacitiveNetwork, ResistiveSwitchPassesAReducedChargeBetweenTriregs) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  wire a;\n"
      "  reg b, c;\n"
      "  trireg (large) la;\n"
      "  trireg (small) sm;\n"
      "  assign (strong0, strong1) a = 1'b1;\n"
      "  tranif1 t1 (a, la, b);\n"
      "  rtranif0 t2 (la, sm, c);\n"
      "  initial begin\n"
      "    b = 1; c = 0;\n"
      "    #1 $display(\"%v %v\", la, sm);\n"
      "    #9 b = 0;\n"
      "    #1 $display(\"%v %v\", la, sm);\n"
      "    #9 c = 1;\n"
      "    #1 $display(\"%v %v\", la, sm);\n"
      "    #9 c = 0;\n"
      "    #1 $display(\"%v %v\", la, sm);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "St1 Pu1\nLa1 Me1\nLa1 Sm1\nLa1 Me1\n");
}

TEST(CapacitiveNetwork, TranPassesTheLargerChargeWholeAndRtranReducesIt) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  reg a, c;\n"
      "  trireg (large) la;\n"
      "  trireg (small) sm1, sm2;\n"
      "  nmos n (la, c, a);\n"
      "  tran t1 (la, sm1);\n"
      "  rtran t2 (la, sm2);\n"
      "  initial begin\n"
      "    a = 1; c = 0;\n"
      "    #1 $display(\"%v %v %v\", la, sm1, sm2);\n"
      "    #9 a = 0;\n"
      "    #1 $display(\"%v %v %v\", la, sm1, sm2);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "St0 St0 Pu0\nLa0 La0 Me0\n");
}

TEST(CapacitiveNetwork, VectorTriregJoinedOnOneBitTakesTheLargersValueThere) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  reg a, b;\n"
      "  reg [1:0] c;\n"
      "  trireg (large) [1:0] la;\n"
      "  trireg (small) [1:0] sm;\n"
      "  nmos n0 (la[0], c[0], a);\n"
      "  nmos n1 (la[1], c[1], a);\n"
      "  tranif1 t0 (la[0], sm[0], b);\n"
      "  tranif1 t1 (la[1], sm[1], 1'b0);\n"
      "  initial begin\n"
      "    b = 0; a = 1; c = 2'b01;\n"
      "    #10 a = 0;\n"
      "    #10 b = 1;\n"
      "    #1 $display(\"%b %b %v %v\", la, sm, sm[0], sm[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "01 x1 La1 SmX\n");
}

TEST(CapacitiveNetwork, EqualVectorTriregsGoToXOnlyOnTheBitsWhereTheyDiffer) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  reg a, b;\n"
      "  reg [1:0] c, d;\n"
      "  trireg (medium) [1:0] me1, me2;\n"
      "  nmos n0 (me1[0], c[0], a);\n"
      "  nmos n1 (me1[1], c[1], a);\n"
      "  nmos n2 (me2[0], d[0], a);\n"
      "  nmos n3 (me2[1], d[1], a);\n"
      "  tranif1 t0 (me1[0], me2[0], b);\n"
      "  tranif1 t1 (me1[1], me2[1], b);\n"
      "  initial begin\n"
      "    b = 0; a = 1; c = 2'b01; d = 2'b11;\n"
      "    #10 a = 0;\n"
      "    #10 b = 1;\n"
      "    #1 $display(\"%b %b\", me1, me2);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "x1 x1\n");
}

TEST(CapacitiveNetwork, DriveArrivingAtTheTriregsOwnChargeStrengthDrivesIt) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  reg a, d, e;\n"
      "  wire w;\n"
      "  trireg (medium) m;\n"
      "  nmos n (m, d, a);\n"
      "  assign (weak0, weak1) w = e ? 1'b1 : 1'bz;\n"
      "  rtran r (w, m);\n"
      "  initial begin\n"
      "    a = 1; d = 0; e = 0;\n"
      "    #10 a = 0;\n"
      "    #1 $display(\"%b %v\", m, m);\n"
      "    #9 e = 1;\n"
      "    #1 $display(\"%b %v\", m, m);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0 Me0\n1 Me1\n");
}

}  // namespace
