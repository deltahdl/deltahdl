#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>
#include <vector>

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
    "  parameter int D1 [] = '{1, 2, 3};\n"
    "  parameter int QQ [$] = '{4, 5};\n"
    "  parameter string SS [int] = '{1: \"hi\"};\n"
    "  parameter real RA [string] = '{\"x\": 1.5};\n"
    "  localparam int P1 = AI[3];\n"
    "  localparam int P2 = AS[\"a_long_key_name\"];\n"
    "  localparam int P3 = AB[5];\n"
    "  localparam int P4 = AT[9];\n"
    "  localparam int P5 = AW[2];\n"
    "  localparam int P6 = AI[-1];\n"
    "  localparam int P7 = F[1];\n"
    "  localparam int A1 = AI[4] + 40;\n"
    "  localparam int A2 = AS[\"a_long\"] + 40;\n"
    "  localparam int A3 = AW[7] + 40;\n"
    "  localparam int A4 = AI['x] + 40;\n"
    "  localparam int LD = AD[1] * 10 + AD[2];\n"
    "  localparam int N1 = AF[3][1];\n"
    "  localparam int N2 = AF[9][1] + 40;\n"
    "  localparam int N3 = DD[1][0];\n"
    "  localparam int N4 = DD[5][0] + 40;\n"
    "  localparam int N5 = DD[1][5] + 40;\n"
    "  localparam int N6 = QQ[1] * 10 + QQ[2] + 40;\n"
    "  localparam int N7 = AF[3][5] + 40;\n"
    "  localparam int N8 = D1[1] * 10 + D1[3] + 40;\n"
    "  localparam string LS = SS[1];\n"
    "  localparam string LE = SS[2];\n"
    "  localparam real LR = RA[\"x\"];\n"
    "  localparam real LZ = RA[\"y\"];\n"
    "  logic [AI[3]:0] wa;\n"
    "  logic [AD[7] + AI[4] + QQ[2] + DD[1][5] + AF[3][5]:0] wz;\n"
    "  logic [AS[\"a_long_key_name\"] + AB[5] + AT[9] + AW[2] + AI[-1]:0] wk;\n"
    "  logic [D1[3] + D1[2]:0] wd1;\n";

std::string KeyedParamReads(std::string_view prefix) {
  return std::format(
      "  initial begin\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", {0}P1, {0}P2, {0}P3,\n"
      "        {0}P4, {0}P5, {0}P6, {0}P7);\n"
      "    $display(\"%0d %0d %0d %0d %0d\", {0}A1, {0}A2, {0}A3, {0}A4,\n"
      "        {0}LD);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", {0}N1, {0}N2,\n"
      "        {0}N3, {0}N4, {0}N5, {0}N6, {0}N7, {0}N8);\n"
      "    $display(\"%s|%s| %0.1f %0.1f %0d %0d %0d %0d\", {0}LS, {0}LE,\n"
      "        {0}LR, {0}LZ, $bits({0}wa), $bits({0}wz), $bits({0}wk),\n"
      "        $bits({0}wd1));\n"
      "  end\n",
      prefix);
}

constexpr std::string_view kKeyedParamsPrinted =
    "8 7 4 1 3 2 2\n"
    "40 40 40 40 59\n"
    "2 40 2 40 40 90 40 60\n"
    "hi|| 1.5 0.0 9 10 18 4\n";

std::vector<std::string> KeyedParamPlaces(
    std::string_view params, std::string (*reads)(std::string_view)) {
  return {
      std::format("module top;\n{}{}endmodule\n", params, reads("")),
      std::format("package pk;\n{}endpackage\nmodule top;\n{}endmodule\n",
                  params, reads("pk::")),
      std::format("{}module top;\n{}endmodule\n", params, reads("")),
      std::format("module top;\n  if (1) begin : g\n{}{}  end\nendmodule\n",
                  params, reads("")),
      std::format("interface ifc;\n{}endinterface\nmodule top;\n  ifc i();\n"
                  "{}endmodule\n",
                  params, reads("i.")),
      std::format("program pr;\n{}{}endprogram\nmodule top;\n  pr p();\n"
                  "endmodule\n",
                  params, reads("")),
  };
}

TEST(UnsizedArrayParameterReads,
     AnAssociativeParametersElementFoldsByItsKeyInEachScope) {
  for (const std::string& src :
       KeyedParamPlaces(kKeyedParams, KeyedParamReads)) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), kKeyedParamsPrinted) << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

constexpr std::string_view kKeyedRunTimeParams =
    "  typedef byte key_t;\n"
    "  parameter int AI [int] = '{3: 8, -1: 2};\n"
    "  parameter int AS [string] = '{\"a\": 6, \"a_long_key_name\": 7};\n"
    "  parameter int AT [key_t] = '{9: 1};\n"
    "  parameter int AW [*] = '{2: 3};\n"
    "  parameter int AD [int] = '{1: 5, default: 9};\n"
    "  parameter string SS [int] = '{1: \"hi\"};\n"
    "  parameter real RA [string] = '{\"x\": 1.5};\n";

std::string KeyedRunTimeReads(std::string_view prefix) {
  return std::format(
      "  int k, r, v;\n"
      "  initial begin\n"
      "    v = {0}AI[3];\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %s|%s|\", v, {0}AI[-1],\n"
      "        {0}AI[4], {0}AS[\"a_long_key_name\"], {0}AT[9], {0}AW[2],\n"
      "        {0}AD[1], {0}AD[2], {0}SS[1], {0}SS[2]);\n"
      "    $display(\"%0d %0d %0d %0d %.1f %.1f\", {0}AI.num(),\n"
      "        {0}AS.num(), {0}AS.exists(\"a\"), {0}AS.exists(\"z\"),\n"
      "        {0}RA[\"x\"], {0}RA[\"y\"]);\n"
      "    r = {0}AI.first(k); $write(\"%0d %0d \", r, k);\n"
      "    r = {0}AI.next(k); $display(\"%0d %0d\", r, k);\n"
      "  end\n",
      prefix);
}

constexpr std::string_view kKeyedRunTimePrinted =
    "8 2 0 7 1 3 5 9 hi||\n"
    "2 2 1 0 1.5 0.0\n"
    "1 -1 1 3\n";

TEST(UnsizedArrayParameterReads,
     AnAssociativeParameterIsReadByItsKeysWhileTheDesignRuns) {
  for (const std::string& src :
       KeyedParamPlaces(kKeyedRunTimeParams, KeyedRunTimeReads)) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), kKeyedRunTimePrinted) << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

constexpr std::string_view kWrittenTypePackage =
    "package tp;\n"
    "  typedef shortint k_t;\n"
    "endpackage\n";

constexpr std::string_view kWrittenTypeParams =
    "  parameter type IT = byte;\n"
    "  parameter type ET = int;\n"
    "  typedef int e_t;\n"
    "  int tr;\n"
    "  parameter e_t AE [int] = '{1: 5};\n"
    "  parameter ET AP [IT] = '{2: 6};\n"
    "  parameter int AK [tp::k_t] = '{3: 7};\n"
    "  parameter type(tr) AR [string] = '{\"r\": 8};\n"
    "  localparam int L1 = AE[1];\n"
    "  localparam int L2 = AP[2];\n"
    "  localparam int L3 = AK[3];\n"
    "  localparam int L4 = AR[\"r\"];\n"
    "  localparam int L5 = AE[9] + AP[9] + AK[9] + AR[\"z\"] + 40;\n"
    "  logic [AP[2]:0] w;\n"
    "  function automatic int lf();\n"
    "    localparam int LF = AE[1] * 10 + AK[4] + 40;\n"
    "    return LF;\n"
    "  endfunction\n"
    "  function automatic int lb();\n"
    "    begin : b\n"
    "      localparam int LB = AP[2] * 2;\n"
    "      return LB;\n"
    "    end\n"
    "  endfunction\n";

std::string WrittenTypeReads(std::string_view prefix) {
  return std::format(
      "  initial begin\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", {0}L1, {0}L2, {0}L3, {0}L4,\n"
      "        {0}L5, $bits({0}w));\n"
      "    $display(\"%0d %0d\", {0}lf(), {0}lb());\n"
      "    $display(\"%0d %0d %0d %0d %0d\", {0}AE[1], {0}AP[2], {0}AK[3],\n"
      "        {0}AR[\"r\"], {0}AK.num());\n"
      "  end\n",
      prefix);
}

TEST(UnsizedArrayParameterReads,
     AnAssociativeParameterOfEveryWrittenTypeFoldsAndReadsByKeyInEachScope) {
  for (const std::string& place :
       KeyedParamPlaces(kWrittenTypeParams, WrittenTypeReads)) {
    SimFixture f;
    const std::string kSrc = std::string(kWrittenTypePackage) + place;
    EXPECT_EQ(RunCapture(kSrc, f), "5 6 7 8 40 7\n90 12\n5 6 7 8 1\n") << kSrc;
    EXPECT_FALSE(f.has_errors) << kSrc;
  }
}

}  // namespace
