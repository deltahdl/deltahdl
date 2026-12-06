#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kUnsizedParams =
    "  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } s_t;\n"
    "  parameter logic [7:0] D [] = '{8'h6C, 8'h9A};\n"
    "  parameter logic [7:0] Q [$] = '{8'h12, 8'h34};\n"
    "  parameter s_t S [$] = '{8'hAB, 8'hCD};\n"
    "  localparam int SQ [$] = '{1, 2};\n"
    "  int nq [$];\n"
    "  localparam type(nq) PTQ = '{3, 4};\n"
    "  localparam int LD = D[1][3];\n"
    "  localparam int LDP = D[1][7:4];\n"
    "  localparam int LQ = Q[1][2];\n"
    "  localparam int LQP = Q[0][7:4];\n"
    "  localparam int LS = S[1].hi;\n"
    "  logic [D[1][7:4]:0] wd;\n"
    "  logic [Q[1][7:4]:0] wq;\n"
    "  logic [S[0].lo:0] ws;\n"
    "  logic [D[0][3]:0] wb;\n";

std::string UnsizedParamReads(std::string_view prefix) {
  return std::format(
      "  initial begin\n"
      "    $display(\"%h %h %h %h %h %h %h %h %h\",\n"
      "        {0}D[1][3], {0}D[1][2], {0}D[5][3], {0}D[0], {0}D[1][7:4],\n"
      "        {0}Q[1][2], {0}Q[0][7:4], {0}S[1].hi, {0}S[0]);\n"
      "    $display(\"%0d %0d %h %0d %0d %0d %0d\",\n"
      "        {0}D.size(), {0}Q.size(), {0}Q[$], {0}SQ.size(), {0}SQ[$],\n"
      "        {0}PTQ.size(), {0}PTQ[$]);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\",\n"
      "        {0}LD, {0}LDP, {0}LQ, {0}LQP, {0}LS, $bits({0}wd),\n"
      "        $bits({0}wq), $bits({0}ws), $bits({0}wb));\n"
      "  end\n",
      prefix);
}

constexpr std::string_view kUnsizedParamsPrinted =
    "1 0 x 6c 9 1 1 c ab\n"
    "2 2 34 2 2 2 4\n"
    "1 9 1 1 12 10 4 12 2\n";

TEST(UnsizedArrayParameterReads, ModuleParameterElementsReadTheirValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::format("module top;\n{}{}endmodule\n",
                                   kUnsizedParams, UnsizedParamReads("")),
                       f),
            kUnsizedParamsPrinted);
}

TEST(UnsizedArrayParameterReads, PackageParameterElementsReadTheirValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::format("package pk;\n{}endpackage\n"
                                   "module top;\n{}endmodule\n",
                                   kUnsizedParams, UnsizedParamReads("pk::")),
                       f),
            kUnsizedParamsPrinted);
}

TEST(UnsizedArrayParameterReads,
     CompilationUnitParameterElementsReadTheirValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::format("{}module top;\n{}endmodule\n",
                                   kUnsizedParams, UnsizedParamReads("")),
                       f),
            kUnsizedParamsPrinted);
}

constexpr std::string_view kKeyedParams =
    "  typedef byte key_t;\n"
    "  localparam int N = 2;\n"
    "  parameter int F [N] = '{1, 2};\n"
    "  parameter int AI [int] = '{3: 8, -1: 2};\n"
    "  parameter int AS [string] = '{\"a\": 6, \"a_long_key_name\": 7};\n"
    "  parameter int AB [byte] = '{5: 4};\n"
    "  parameter int AT [key_t] = '{9: 1};\n"
    "  parameter int AW [*] = '{2: 3};\n"
    "  parameter int AD [int] = '{1: 5, default: 9};\n"
    "  parameter int AF [int][2] = '{3: '{1, 2}};\n"
    "  parameter int DD [][] = '{'{1}, '{2}};\n"
    "  parameter string SS [int] = '{1: \"hi\"};\n"
    "  parameter real RA [string] = '{\"x\": 1.5};\n"
    "  localparam int LP = AI[3] + AS[\"a_long_key_name\"] + AB[5] + AT[9] +\n"
    "                      AW[2] + AI[-1] + F[1];\n"
    "  localparam int LA = AI[4] + AS[\"a_long\"] + AW[7] + AI['x] + 40;\n"
    "  localparam int LD = AD[1] * 10 + AD[2];\n"
    "  localparam int LN = AF[3][1] * 10 + AF[9][1] + DD[1][0] * 100 +\n"
    "                      DD[5][0] + DD[1][5];\n"
    "  localparam string LS = SS[1];\n"
    "  localparam string LE = SS[2];\n"
    "  localparam real LR = RA[\"x\"];\n"
    "  localparam real LZ = RA[\"y\"];\n"
    "  logic [AI[3]:0] wa;\n";

std::string KeyedParamReads(std::string_view prefix) {
  return std::format(
      "  initial $display(\"%0d %0d %0d %0d %s|%s| %0.1f %0.1f %0d\",\n"
      "      {0}LP, {0}LA, {0}LD, {0}LN, {0}LS, {0}LE, {0}LR, {0}LZ,\n"
      "      $bits({0}wa));\n",
      prefix);
}

constexpr std::string_view kKeyedParamsPrinted =
    "27 40 59 220 hi|| 1.5 0.0 9\n";

TEST(UnsizedArrayParameterReads,
     AnAssociativeParametersElementFoldsByItsKeyInEachScope) {
  {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format("module top;\n{}{}endmodule\n",
                                     kKeyedParams, KeyedParamReads("")),
                         f),
              kKeyedParamsPrinted);
    EXPECT_FALSE(f.has_errors);
  }
  {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format("package pk;\n{}endpackage\n"
                                     "module top;\n{}endmodule\n",
                                     kKeyedParams, KeyedParamReads("pk::")),
                         f),
              kKeyedParamsPrinted);
    EXPECT_FALSE(f.has_errors);
  }
  {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format("{}module top;\n{}endmodule\n",
                                     kKeyedParams, KeyedParamReads("")),
                         f),
              kKeyedParamsPrinted);
    EXPECT_FALSE(f.has_errors);
  }
}

}  // namespace
