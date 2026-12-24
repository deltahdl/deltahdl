#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <initializer_list>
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

constexpr std::string_view kBoundVaries =
    "non-indexed part-select bounds shall be constant expressions";
constexpr std::string_view kReversed =
    "part-select's first index must address a more significant bit than its "
    "second index";
constexpr std::string_view kWidthVaries =
    "indexed part-select width must be a constant expression";
constexpr std::string_view kWidthNotPositive =
    "indexed part-select width must be a positive constant";

struct SelectInScope {
  std::string_view item;
  std::string_view report = "";
};

void ExpectSelectsJudged(std::initializer_list<SelectInScope> selects) {
  for (const SelectInScope& select : selects) {
    const std::string kDesign = std::format(
        "module m;\n"
        "  localparam W = 4, N = 0;\n"
        "  logic [31:0] v; logic [15:0] r; int q [$], a [3];\n"
        "  typedef union tagged {{ void No; int V; }} u_t; u_t u;\n"
        "  {}\n"
        "endmodule\n",
        select.item);
    SCOPED_TRACE(kDesign);
    ElabFixture f;
    ElaborateSrc(kDesign, f);
    if (select.report.empty()) {
      EXPECT_EQ(ErrorsOf(f.diag.Diagnostics()), "");
    } else {
      EXPECT_TRUE(
          ReportedError(f.diag.Diagnostics(), select.report, 5, "11.5.1"));
    }
  }
}

TEST(SelectBoundScope, AConstantOfABlockOrASubroutineIsABoundAndAWidth) {
  ExpectSelectsJudged(
      {{"initial begin localparam K = 8; r = v[K-1:0]; r = v[0 +: K]; end"},
       {"initial begin parameter K = 8; r = v[K-1:0]; r = v[0 +: K]; end"},
       {"initial begin : b localparam K = 8; "
        "begin r = v[K-1:0]; r = v[0 +: K]; end end"},
       {"initial fork localparam K = 8; "
        "begin r = v[K-1:0]; r = v[0 +: K]; end join"},
       {"task t; localparam K = 8; r = v[K-1:0]; endtask"},
       {"function void f(); localparam K = 8; r = v[K-1:0]; endfunction"},
       {"initial begin localparam K = 2, J = K * 4; "
        "r = v[J-1:0]; r = v[0 +: J]; end"},
       {"initial begin typedef enum {A = 7} e_t; "
        "r = v[A:0]; r = v[0 +: A]; end"},
       {"initial begin enum {A = 7} e; r = v[A:0]; r = v[0 +: A]; end"}});
}

TEST(SelectBoundScope, ABlocksConstantIsUsedBeforeTheModules) {
  ExpectSelectsJudged(
      {{"initial begin localparam W = 8; r = v[W-1:4]; end"},
       {"initial begin localparam W = 8; r = v[4:W]; end", kReversed},
       {"initial begin localparam N = 8; r = v[0 +: N]; end"},
       {"initial begin localparam W = 0; r = v[0 +: W]; end",
        kWidthNotPositive},
       {"initial begin typedef enum {W = 8} e_t; r = v[W-1:4]; end"},
       {"initial begin typedef enum {W = 8} e_t; r = v[4:W]; end", kReversed},
       {"initial begin enum {N = 8} e; r = v[0 +: N]; end"},
       {"initial begin enum {W = 0} e; r = v[0 +: W]; end", kWidthNotPositive},
       {"initial begin let W = 8; r = v[W-1:4]; end"},
       {"initial begin localparam type T = byte; T x; r = v[W-1:0]; end"}});
}

TEST(SelectBoundScope, AVariableThatHidesTheModulesConstantIsNoBound) {
  ExpectSelectsJudged(
      {{"initial begin int W; r = v[W:0]; end", kBoundVaries},
       {"initial begin int W; r = v[0 +: W]; end", kWidthVaries},
       {"initial for (int W = 1; W < 3; W++) r = v[W:0];", kBoundVaries},
       {"initial for (int W = 1; W < 3; W++) r = v[0 +: W];", kWidthVaries},
       {"initial foreach (a[W]) r = v[W:0];", kBoundVaries},
       {"initial foreach (a[W]) r = v[0 +: W];", kWidthVaries},
       {"function void f(int W); r = v[W:0]; endfunction", kBoundVaries},
       {"task t(int W); r = v[W:0]; endtask", kBoundVaries},
       {"initial r = q.sum(W) with (v[W:0]);", kBoundVaries},
       {"initial r = q.sum(W) with (v[0 +: W]);", kWidthVaries}});
}

TEST(SelectBoundScope, AnIdentifierOfAPatternIsNoBound) {
  ExpectSelectsJudged(
      {{"initial if (u matches tagged V .W) r = v[W:0];", kBoundVaries},
       {"initial if (u matches tagged V .W) r = v[0 +: W];", kWidthVaries},
       {"initial if (u matches tagged V .W &&& v[W:0] == 1) r = 0;",
        kBoundVaries},
       {"initial case (u) matches tagged V .W : r = v[W:0]; endcase",
        kBoundVaries},
       {"initial r = u matches tagged V .W ? v[W:0] : 0;", kBoundVaries},
       {"initial if (u matches tagged V .W) r = W; else r = v[W-1:0];"}});
}

TEST(SelectBoundScope, AVariableOfARandsequenceIsNoBound) {
  ExpectSelectsJudged(
      {{"initial randsequence (s) s : p(3); "
        "void p(int W) : { r = v[W:0]; }; endsequence",
        kBoundVaries},
       {"initial randsequence (s) s : { int W; r = v[W:0]; }; endsequence",
        kBoundVaries},
       {"initial randsequence (s) s : a := 1 { int W; r = v[W:0]; }; "
        "a : { r = 0; }; endsequence",
        kBoundVaries}});
}

TEST(SelectBoundScope, AVariableOfAnotherScopeLeavesTheModulesConstant) {
  ExpectSelectsJudged(
      {{"initial begin int W; W = 1; r = W; end initial r = v[W-1:0];"},
       {"initial begin begin int W; W = 1; r = W; end r = v[W-1:0]; end"},
       {"function void f(int W); r = W; endfunction initial r = v[W-1:0];"},
       {"initial begin begin int W; W = 1; r = W; end r = v[0 +: W]; end"}});
}

TEST(SelectBoundScope, ALocalVectorIsNotJudgedByTheModulesRange) {
  ExpectSelectsJudged(
      {{"initial begin logic [0:31] v; r = v[0:3]; end"},
       {"function void f(logic [0:31] v); r = v[0:3]; endfunction"},
       {"logic [0:31] p [$]; initial r = p.sum(v) with (v[0:3]);"}});
}

}  // namespace
