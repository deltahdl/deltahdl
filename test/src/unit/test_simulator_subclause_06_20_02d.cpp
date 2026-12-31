#include <gtest/gtest.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_operand_sweep.h"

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

constexpr std::array<std::string_view, 11> kClassArrayParams = {
    "parameter logic [1:0][3:0] D [] = '{8'h6C, 8'h9A}",
    "parameter logic [1:0][3:0] Q [$] = '{8'h12, 8'h34}",
    "parameter logic [1:0][3:0] A [2] = '{8'h56, 8'h78}",
    "parameter logic [7:0] V [$] = '{8'h0F, 8'hE1}",
    "parameter s_t S [] = '{8'hAB, 8'hCD}",
    "parameter int ND [] = '{1, 2, 3}",
    "parameter int NQ [$] = '{4, 5}",
    "parameter int AI [int] = '{3: 8, -1: 2}",
    "parameter int AS [string] = '{\"a\": 6, \"bb\": 7}",
    "parameter int AW [*] = '{2: 3}",
    "parameter int AD [int] = '{1: 5, default: 9}",
};

constexpr std::string_view kClassArrayParamReads =
    "  localparam int LD = D[1][1];\n"
    "  localparam int LDP = D[1][1][3:2];\n"
    "  localparam int LQ = Q[0][1];\n"
    "  localparam int LE = D[0] + Q[1];\n"
    "  localparam int LA = A[1][1];\n"
    "  localparam int LV = V[1][3:0];\n"
    "  localparam int LS = S[1].hi;\n"
    "  localparam int LN = ND[3] + ND['x] + NQ[2] + NQ['x] + ND[1] + NQ[1] +\n"
    "                      40;\n"
    "  localparam int LK = AI[3] + AS[\"bb\"] + AW[2] + AD[2] + AI[4] +\n"
    "                      AI['x] + AS[\"z\"] + AW[7] + 40;\n"
    "  localparam int LM = AI.num() * 10 + AS.exists(\"a\") * 2 +\n"
    "                      AS.exists(\"z\");\n"
    "  static logic [D[1][1]:0] w;\n"
    "  static logic [Q[0][1] + A[1][1]:0] wq;\n"
    "  static logic [AI[3] + AS[\"bb\"] + AW[2] + AD[2] + AI[4]:0] wk;\n"
    "  static logic [AI.num() + AS.exists(\"a\"):0] wm;\n"
    "  static logic [ND[3] + NQ[2] + ND[1] + S[0].lo:0] wn;\n"
    "  static function string s();\n"
    "    return {$sformatf(\"%h %h %h %h %h %h %0d %0d %h\", D[0], Q[1],\n"
    "        A[1], V[1], S[1], Q[$], Q.size(), D.size(), D[5]),\n"
    "        $sformatf(\" %0d %0d %0d %0d %0d %0d %0d\",\n"
    "        ND[3] + ND['x] + NQ[2] + NQ['x] + ND[1] + NQ[1], AI[3],\n"
    "        AI[-1], AI[4], AI['x], AS[\"bb\"], AS[\"z\"]),\n"
    "        $sformatf(\" %0d %0d %0d %0d %0d %0d\", AW[2], AW[7], AD[1],\n"
    "        AD[2], AI.num(), AS.exists(\"a\") * 2 + AS.exists(\"z\")),\n"
    "        $sformatf(\" %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", LD,\n"
    "        LDP, LQ, LE, LA, LV, LS, LN, LK, LM),\n"
    "        $sformatf(\" %0d %0d %0d %0d %0d\", $bits(w), $bits(wq),\n"
    "        $bits(wk), $bits(wm), $bits(wn))};\n"
    "  endfunction\n"
    "  function string n(); return s(); endfunction\n"
    "endclass\n";

std::string ClassArrayParamModule(std::string_view scope) {
  return std::format(
      "module m;\n"
      "  C c = new;\n"
      "  initial begin\n"
      "    $display(\"%s\", {0}s());\n"
      "    $display(\"%s\", c.n());\n"
      "    $display(\"%h %h %h %0d %0d %0d %0d %0d %0d\", {0}D[0], {0}Q[1],\n"
      "        {0}Q[$], {0}Q.size(), {0}D.size(), {0}AI[3], {0}AS[\"bb\"],\n"
      "        {0}AI.num(), {0}LK);\n"
      "  end\n"
      "endmodule\n",
      scope);
}

std::vector<std::string> ClassArrayParamPlaces() {
  const std::string kTypes =
      "typedef struct packed { logic [3:0] hi; logic [3:0] lo; } s_t;\n";
  std::string body = kTypes + "class C;\n";
  std::string ports = kTypes + "class C #(";
  for (size_t i = 0; i < kClassArrayParams.size(); ++i) {
    body += std::format("  {};\n", kClassArrayParams[i]);
    ports += std::format("{}\n    {}", i == 0 ? "" : ",", kClassArrayParams[i]);
  }
  ports += ");\n";
  return {
      body + std::string(kClassArrayParamReads) + ClassArrayParamModule("C::"),
      ports + std::string(kClassArrayParamReads) +
          ClassArrayParamModule("C#()::")};
}

constexpr std::string_view kClassArrayParamsPrinted =
    "6c 34 78 e1 cd 34 2 2 xx 7 8 2 0 0 7 0 3 0 5 9 2 2 9 2 1 160 7 1 12 47 "
    "67 22 10 9 28 4 14\n"
    "6c 34 78 e1 cd 34 2 2 xx 7 8 2 0 0 7 0 3 0 5 9 2 2 9 2 1 160 7 1 12 47 "
    "67 22 10 9 28 4 14\n"
    "6c 34 34 2 2 8 7 2 67\n";

TEST(UnsizedArrayParameterReads,
     AClassesUnsizedAndAssociativeParametersReadTheirElements) {
  for (const std::string& src : ClassArrayParamPlaces()) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), kClassArrayParamsPrinted) << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(RealValueOfAnIntegralConstantSim,
     APackagesOrTheUnitsConstantIsRoundedAndARealOneKeepsItsFraction) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  localparam int KI = -5.7;\n"
                       "  localparam byte KB = 257.6;\n"
                       "  localparam [3:0] KW = 17.6;\n"
                       "  localparam signed KS = 5.7;\n"
                       "  localparam signed KN = -2.5;\n"
                       "  localparam signed [4:0] KZ = 5.7;\n"
                       "  localparam real KR = 5.7;\n"
                       "  localparam KU = 5.7;\n"
                       "endpackage\n"
                       "localparam signed US = -5.7;\n"
                       "localparam UU = 2.5;\n"
                       "module m;\n"
                       "  import pk::*;\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", pk::KI, KB, KW,\n"
                       "             pk::KS, KN);\n"
                       "    $display(\"%.1f %.1f %0d %.1f\", KR, pk::KU, US,\n"
                       "             UU);\n"
                       "    $display(\"%0d %0d\", $bits(pk::KS), KS / 4);\n"
                       "    $display(\"%0d %0d\", KZ, $bits(pk::KZ));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "-6 2 2 6 -3\n5.7 5.7 -6 2.5\n32 1\n6 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(RealValueOfAnIntegralConstantSim,
     AClassConstantDeclaredOnlyAsSignedIsRounded) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  class P;\n"
                       "    localparam signed PS = -5.7;\n"
                       "  endclass\n"
                       "endpackage\n"
                       "package tk;\n"
                       "  typedef logic [3:0] n_t;\n"
                       "endpackage\n"
                       "class T #(parameter tk::n_t TP = 17);\n"
                       "  static function void show();\n"
                       "    $display(\"%0d %0d\", TP, $bits(TP));\n"
                       "  endfunction\n"
                       "endclass\n"
                       "class C #(parameter signed CP = 5.7);\n"
                       "  localparam signed CS = 2.5;\n"
                       "  localparam CU = 2.5;\n"
                       "  localparam real CR = 5.7;\n"
                       "  function void show();\n"
                       "    $display(\"%0d %0d %.1f %.1f\", CP, CS, CU, CR);\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module m;\n"
                       "  C #() c = new;\n"
                       "  C #(7.5) d = new;\n"
                       "  initial begin\n"
                       "    c.show();\n"
                       "    d.show();\n"
                       "    T#()::show();\n"
                       "    T#(18)::show();\n"
                       "    $display(\"%0d %0d %0d\", C#()::CP, C#()::CS,\n"
                       "             pk::P::PS);\n"
                       "    $display(\"%0d %0d\", $bits(C#()::CS),\n"
                       "             C#()::CP / 4);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "6 3 2.5 5.7\n8 3 2.5 5.7\n1 4\n2 4\n6 3 -6\n32 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ValueParameterAssignmentSim, AConstantIsExtendedByTheTypeItHas) {
  constexpr std::string_view kWide = "logic [7:0] y";
  ExpectAssignSweepTo(
      kWide, "localparam logic signed [3:0] S = 4'b1000; logic [3:0] a, b", "S",
      1, [](uint64_t, uint64_t) { return uint64_t{0xF8}; });
  ExpectAssignSweepTo(kWide, "parameter P = 3'sb100; logic [3:0] a, b", "P", 1,
                      [](uint64_t, uint64_t) { return uint64_t{0xFC}; });
}

TEST(ValueParameterAssignmentSim, ASelectOfAConstantCountsFromItsBounds) {
  ExpectAssignSweep("localparam logic [7:4] Q = 4'b1000; logic [3:0] a, b",
                    "a & {Q[7], Q[7], Q[4], Q[7]}", 1,
                    [](uint64_t a, uint64_t) { return a & 0xDU; });
}

}  // namespace
