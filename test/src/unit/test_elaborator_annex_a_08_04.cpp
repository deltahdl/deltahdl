#include <gtest/gtest.h>

#include <cstdint>
#include <string_view>

#include "elaborator/const_eval.h"
#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "fixture_evaluator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(PrimaryElaboration, IntegerLiteralElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  assign x = 8'd42;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PrimaryElaboration, ConstantPrimaryParameterElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter P = 8;\n"
      "  logic [P-1:0] x;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PrimaryElaboration, HierarchicalIdentifierSelectElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] data;\n"
      "  logic x;\n"
      "  assign x = data[3];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PrimaryElaboration, ConcatenationWithRangeElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  logic [3:0] x;\n"
      "  initial x = {a, b}[3:0];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PrimaryElaboration, PackageScopedEnumIdentifierElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package pkg;\n"
      "  typedef enum { COLOR_RED, COLOR_GREEN, COLOR_BLUE } color_t;\n"
      "endpackage\n"
      "module m;\n"
      "  import pkg::*;\n"
      "  int x;\n"
      "  initial x = COLOR_GREEN;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PrimaryElaboration, NullPrimaryElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  class C; endclass\n"
      "  initial begin\n"
      "    C c;\n"
      "    c = null;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PrimaryElaboration, NullIsAConstantPrimary) {
  EvalFixture e;
  EXPECT_TRUE(IsConstantExpr(ParseExprFrom("null", e), {}));
  EXPECT_FALSE(IsConstantExpr(ParseExprFrom("nil", e), {}));
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "endclass\n"
      "module m(input var C h = null, input var int k = $random);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "default value of port 'h' is not a constant "
                             "expression",
                             3, "23.2.2.4"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "default value of port 'k' is not a constant "
                            "expression",
                            3, "23.2.2.4"));
}

TEST(PrimaryElaboration, ALetCallIsConstantOnlyWhereItsBodyIs) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  parameter int K = 3;\n"
      "  int v;\n"
      "  let g(a) = a + v;\n"
      "  let h(a) = a + K;\n"
      "  localparam int P = g(1);\n"
      "  localparam int Q = h(v);\n"
      "  localparam int R = h(1);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'P' initializer is not a constant expression", 6, "6.20.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'Q' initializer is not a constant expression", 7, "6.20.4"));
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'R' initializer is not a constant expression", 8, "6.20.4"));
}

TEST(PrimaryElaboration, AConstantLetExpressionFolds) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter int K = 3;\n"
      "  let w(n = 4) = n * 2;\n"
      "  let s(a = 1, b = 2) = a + b * 10 + K;\n"
      "  localparam int P = w(5);\n"
      "  localparam int D = w();\n"
      "  localparam int S1 = s(3, 4);\n"
      "  localparam int S2 = s(, 5);\n"
      "  localparam int S3 = s(.b(6));\n"
      "  logic [w(4)-1:0] v;\n"
      "  logic [P-1:0] u;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_FALSE(design->top_modules.empty());
  const RtlirModule* mod = design->top_modules[0];
  auto param = [mod](std::string_view name) -> int64_t {
    for (const auto& p : mod->params) {
      if (p.name == name) return p.is_resolved ? p.resolved_value : -1;
    }
    return -1;
  };
  EXPECT_EQ(param("P"), 10);
  EXPECT_EQ(param("D"), 8);
  EXPECT_EQ(param("S1"), 46);
  EXPECT_EQ(param("S2"), 54);
  EXPECT_EQ(param("S3"), 64);
  auto width = [mod](std::string_view name) -> uint32_t {
    for (const auto& var : mod->variables) {
      if (var.name == name) return var.width;
    }
    return 0;
  };
  EXPECT_EQ(width("v"), 8U);
  EXPECT_EQ(width("u"), 10U);
}

TEST(PrimaryElaboration, ALetStandsForNoCallOutsideItsModule) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  function automatic int f(int x); return x + 1; endfunction\n"
      "  localparam int P = f(1);\n"
      "endpackage\n"
      "function automatic int g(int x); return x + 2; endfunction\n"
      "localparam int Q = g(1);\n"
      "module m;\n"
      "  let f(x) = x * 100;\n"
      "  let g(x) = x * 100;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PrimaryElaboration,
     DISABLED_APackageParameterCallsItsPackagesFunctionAndNoModulesLet) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  function automatic int f(int x); return x + 1; endfunction\n"
      "  localparam int P = f(1);\n"
      "  localparam int PP = P + 1;\n"
      "endpackage\n"
      "module m;\n"
      "  let f(x) = x * 100;\n"
      "  localparam int R = p::P;\n"
      "  localparam int S = p::PP;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_FALSE(design->top_modules.empty());
  const auto& params = design->top_modules[0]->params;
  ASSERT_EQ(params.size(), 2u);
  EXPECT_EQ(params[0].resolved_value, 2);
  EXPECT_EQ(params[1].resolved_value, 3);
}

constexpr std::string_view kTypeAsValue = "is a type, not a value";

TEST(PrimaryElaboration, DISABLED_ATypesNameIsNoValue) {
  {
    ElabFixture f;
    ElaborateSrc(R"(module t;
  localparam type T = byte;
  if (1) begin : g
    int y;
    initial y = T;
    int T;
  end
endmodule
)",
                 f);
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTypeAsValue, 5, "A.8.4"));
  }
  {
    ElabFixture f;
    ElaborateSrc(R"(module t;
  localparam type T = byte;
  if (1) begin : g
    int y;
    initial y = T;
  end
endmodule
)",
                 f);
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTypeAsValue, 5, "A.8.4"));
  }
  {
    ElabFixture f;
    ElaborateSrc(R"(module t;
  typedef byte T;
  if (1) begin : g
    int y;
    initial y = T;
    initial #1 $display("%0d", y);
  end
endmodule
)",
                 f);
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTypeAsValue, 5, "A.8.4"));
  }
  {
    ElabFixture f;
    ElaborateSrc(R"(typedef byte UT;
package pk;
  typedef byte PT;
endpackage
class C;
endclass
module t;
  import pk::*;
  typedef byte T;
  wire [7:0] w;
  int y;
  assign w = T;
  initial y = T + 1;
  initial if (T) y = 1;
  initial $display("%0d", T);
  initial T = 4;
  initial y = UT;
  initial y = PT;
  initial y = pk::PT;
  initial y = C;
  initial begin
    typedef byte B;
    y = B;
  end
  function automatic int f(int a);
    return T;
  endfunction
  initial y = f(T);
  always @(T) y = 1;
endmodule
)",
                 f);
    EXPECT_EQ(f.diag.ErrorCount(), 13u);
    ExpectErrorsOn(f.diag.Diagnostics(), kTypeAsValue,
                   {12, 13, 14, 15, 17, 18, 19, 20, 23, 26, 28, 29}, "A.8.4");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTypeAsValue, 16, "A.8.5"));
  }
}

}  // namespace
