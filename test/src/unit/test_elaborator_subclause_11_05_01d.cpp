#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>

#include "elaborator/const_eval.h"
#include "fixture_elaborator.h"
#include "fixture_evaluator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ConstantSelectFold, PartSelectOfSixtyFourBitsOrMoreFolds) {
  EvalFixture f;
  EXPECT_EQ(
      ConstEvalInt(ParseExprFrom("{8'h1, 64'hFFFF_FFFF_FFFF_FFFF}[63:0]", f)),
      -1);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("{8'h5A, 64'h0}[71:64]", f)), 0x5A);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("{8'h5A, 64'h3}[71:0]", f)), 3);
}

TEST(ConstantSelectFold, SelectOutsideTheVectorDoesNotFold) {
  EvalFixture f;
  for (const char* text :
       {"{8'hFF}[9]", "{8'hFF}[-1]", "{8'hFF}[9:6]", "{8'hFF}[1:-2]"}) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(text, f)), std::nullopt) << text;
  }
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("{8'hA5}[3:0]", f)), 5);
}

TEST(ConstantSelectFold, ParameterSelectsFoldThroughTheDeclaredRange) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter logic [127:0] W = {64'h1, 64'hFFFF_FFFF_FFFF_FFFF};\n"
      "  localparam logic [63:0] L = W[63:0];\n"
      "  localparam logic [31:0] P = 32'h1234_5678;\n"
      "  localparam logic [7:0] Q = P[0 +: 8];\n"
      "  localparam logic [7:0] R = P[15 -: 8];\n"
      "  localparam logic [7:0] S = P[12 -: 8];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "L"), -1);
  EXPECT_EQ(ParamValue(design, "Q"), 0x78);
  EXPECT_EQ(ParamValue(design, "R"), 0x56);
  EXPECT_EQ(ParamValue(design, "S"), 0xB3);
}

TEST(ConstantSelectBounds, AConstantCallOrConcatenationIsABound) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  logic [7:0] v, r;\n"
             "  initial begin\n"
             "    r = v[$clog2(8):0];\n"
             "    r = v[{1'b1, 1'b1}:0];\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ConstantSelectBounds, AConcatenationOfAVariableIsNoBound) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] v, r;\n"
      "  logic a;\n"
      "  initial r = v[{1'b0, a}:0];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "non-indexed part-select bounds shall be constant "
                            "expressions",
                            4, "11.5.1"));
}

std::string EnumerationsSelectedOn(std::string_view base) {
  return std::format(
      "module m #(type T = byte, type S = bit);\n"
      "  typedef byte b_t; typedef bit one_t; typedef bit [1:0] two_t;\n"
      "  typedef enum {0} {{X0, X1}} e_t;\n"
      "  typedef e_t again_t;\n"
      "  e_t named; again_t renamed; enum {0} {{Y0, Y1}} placed;\n"
      "  logic r;\n"
      "  initial begin\n"
      "    r = named[0];\n"
      "    r = renamed[0];\n"
      "    r = placed[0];\n"
      "    r = named[0:0];\n"
      "    r = renamed[0:0];\n"
      "    r = placed[0:0];\n"
      "  end\n"
      "endmodule\n",
      base);
}

TEST(EnumerationSelectElaboration, ABaseOfSeveralBitsMakesAVector) {
  for (const char* const kBase :
       {"", "byte", "shortint", "int", "longint", "integer", "time", "b_t", "T",
        "bit [1:0]", "two_t"}) {
    EXPECT_TRUE(ElabOk(EnumerationsSelectedOn(kBase))) << kBase;
  }
}

TEST(EnumerationSelectElaboration, ABaseOfOneBitMakesAScalar) {
  for (const char* const kBase : {"bit", "logic", "reg", "one_t", "S"}) {
    ElabFixture f;
    ElaborateSrc(EnumerationsSelectedOn(kBase), f);
    for (const uint32_t kLine : {8U, 9U, 10U, 11U, 12U, 13U}) {
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          "bit-select or part-select of a scalar is illegal", kLine, "11.5.1"))
          << kBase << " on line " << kLine;
    }
  }
}

TEST(EnumerationSelectElaboration, ANetOfAnEnumerationIsJudgedByItsBase) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire enum integer {A, B} wide;\n"
      "  wire enum logic {C, D} narrow;\n"
      "  wire r, s;\n"
      "  assign r = wide[1];\n"
      "  assign s = narrow[0];\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_FALSE(ErrorOnLine(diags, 5));
  EXPECT_TRUE(ReportedError(
      diags, "bit-select or part-select of a scalar is illegal", 6, "11.5.1"));
}

}  // namespace
