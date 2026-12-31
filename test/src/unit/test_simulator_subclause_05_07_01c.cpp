#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_operand_sweep.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(IntegerLiteralSim, TrailingUnderscoreIsIgnored) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial x = 12_;\n"
                      "endmodule\n",
                      "x"),
            12u);
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial x = 8'hF_;\n"
                      "endmodule\n",
                      "x"),
            15u);
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial x = 4'b10_;\n"
                      "endmodule\n",
                      "x"),
            2u);
}

TEST(IntegerLiteralSim, DoubledUnderscoresAreIgnored) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial x = 1__2;\n"
                      "endmodule\n",
                      "x"),
            12u);
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial x = 8'b1__0;\n"
                      "endmodule\n",
                      "x"),
            2u);
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial x = 'h1___F;\n"
                      "endmodule\n",
                      "x"),
            31u);
}

TEST(IntegerLiteralSim, UnderscoreInTheSizeLeavesTheSize) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  int x;\n"
                      "  initial x = $bits(1_6'h12);\n"
                      "endmodule\n",
                      "x"),
            16u);
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial x = 1_6'h3_FFFF;\n"
                      "endmodule\n",
                      "x"),
            0xFFFFu);
}

TEST(IntegerLiteralSim, UnderscoresInARealOrTimeLiteralAreIgnored) {
  EXPECT_DOUBLE_EQ(RunAndGetReal("module t;\n"
                                 "  real r;\n"
                                 "  initial r = 1__0_.2__5_;\n"
                                 "endmodule\n",
                                 "r"),
                   10.25);
  EXPECT_DOUBLE_EQ(RunAndGetReal("module t;\n"
                                 "  real r;\n"
                                 "  initial r = 2_5e0__1_;\n"
                                 "endmodule\n",
                                 "r"),
                   250.0);
  EXPECT_DOUBLE_EQ(RunAndGetReal("module t;\n"
                                 "  realtime r;\n"
                                 "  initial r = 1__0_ns;\n"
                                 "endmodule\n",
                                 "r"),
                   10.0);
}

struct UnbasedUnsizedForm {
  const char* literal;
  const char* bits;
};

std::string UnbasedUnsizedDesign(const char* literal) {
  std::string src =
      "module s(input logic [3:0] i, output logic [3:0] o);\n"
      "  assign o = i;\n"
      "endmodule\n"
      "module t;\n"
      "  parameter logic [3:0] P = ";
  src += literal;
  src += ";\n  logic [3:0] a;\n  wire [3:0] b;\n  s u(.i(";
  src += literal;
  src += "), .o(b));\n  initial begin\n    a = ";
  src += literal;
  src += ";\n    #1 $display(\"%b %b %b\", a, P, b);\n  end\nendmodule\n";
  return src;
}

TEST(IntegerLiteralSim, EachUnbasedUnsizedFormFillsItsTarget) {
  for (const UnbasedUnsizedForm& c :
       {UnbasedUnsizedForm{"'0", "0000"}, UnbasedUnsizedForm{"'1", "1111"},
        UnbasedUnsizedForm{"'x", "xxxx"}, UnbasedUnsizedForm{"'X", "xxxx"},
        UnbasedUnsizedForm{"'z", "zzzz"}, UnbasedUnsizedForm{"'Z", "zzzz"}}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(UnbasedUnsizedDesign(c.literal), f),
              std::format("{0} {0} {0}\n", c.bits))
        << c.literal;
  }
}

TEST(IntegerLiteralSim, AnAssignmentsLiteralHasTheBitsItsSizeHolds) {
  constexpr const char* kLiterals[][3] = {
      {"[7:0]", "8'o77", "3f\n"},
      {"[7:0]", "'0", "00\n"},
      {"[127:0]", "128'd5", "00000000000000000000000000000005\n"},
      {"[80:0]", "81'd1208925819614629174706177", "100000000000000000001\n"},
      {"[71:0]", "1180591620717411303424", "400000000000000000\n"},
      {"[11:0]", "8'hFFF", "0ff\n"},
      {"[11:0]", "8'd300", "02c\n"},
      {"[95:0]", "80'd1208925819614629174706177",
       "000000000000000000000001\n"}};
  for (const auto& [kRange, kLiteral, kPrinted] : kLiterals) {
    for (const char* process : {"assign", "always_comb"}) {
      SimFixture f;
      EXPECT_EQ(RunCapture(std::format("module t;\n"
                                       "  logic {} y;\n"
                                       "  {} y = {};\n"
                                       "  initial #1 $display(\"%h\", y);\n"
                                       "endmodule\n",
                                       kRange, process, kLiteral),
                           f),
                kPrinted)
          << process << " " << kLiteral;
    }
  }
}

void ExpectPatternMatches(std::string_view keyword, uint32_t width,
                          std::string_view pattern,
                          bool (*matches)(uint64_t sel)) {
  ExpectInputSweep(
      std::format("  logic [{}:0] sel;\n"
                  "  logic y;\n"
                  "  always_comb\n"
                  "    {} (sel)\n"
                  "      {}: y = 1;\n"
                  "      default: y = 0;\n"
                  "    endcase\n",
                  width - 1, keyword, pattern),
      "sel", uint64_t{1} << width,
      [matches](uint64_t sel) -> uint64_t { return matches(sel); });
}

TEST(IntegerLiteralSim, ALeftmostDoNotCareDigitPadsACaseItemToItsSize) {
  ExpectPatternMatches("casez", 8, "8'b?", [](uint64_t) { return true; });
  ExpectPatternMatches("casez", 8, "8'b?1",
                       [](uint64_t sel) { return (sel & 1U) == 1; });
  ExpectPatternMatches("casex", 8, "8'bx1",
                       [](uint64_t sel) { return (sel & 1U) == 1; });
  ExpectPatternMatches("casez", 8, "8'o?1",
                       [](uint64_t sel) { return (sel & 7U) == 1; });
  ExpectPatternMatches("casex", 12, "12'hx1",
                       [](uint64_t sel) { return (sel & 15U) == 1; });
}

TEST(IntegerLiteralSim, ACaseItemsDigitAboveItsSizeIsCutOff) {
  ExpectPatternMatches("casez", 6, "4'b?0000",
                       [](uint64_t sel) { return sel == 0; });
}

TEST(IntegerLiteralSim, AnUnsizedDoNotCareItemReachesTheSelectorsWidth) {
  ExpectInputSweep(
      "  logic [39:0] sel = 0;\n"
      "  logic y;\n"
      "  always_comb\n"
      "    casez (sel)\n"
      "      'b?1: y = 1;\n"
      "      default: y = 0;\n"
      "    endcase\n",
      "{sel[36], sel[2:0]}", 16, [](uint64_t bits) { return bits & 1U; });
}

}  // namespace
