#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "model_gate_declaration.h"

namespace {

TEST(GateDecl, ArraySizeComputation) {
  EXPECT_EQ(ComputeArraySize(0, 3), 4u);
  EXPECT_EQ(ComputeArraySize(3, 0), 4u);
  EXPECT_EQ(ComputeArraySize(1, 4), 4u);
}

TEST(GateDecl, EqualRangeBoundsOneInstance) {
  EXPECT_EQ(ComputeArraySize(5, 5), 1u);
}

TEST(GateDecl, NoRangeSingleInstance) {
  GateDeclInfo info;
  info.has_range = false;
  info.has_name = true;
  info.terminal_count = 3;
  EXPECT_TRUE(ValidateGateDecl(info));
}

TEST(GateArrayElaboration, AbsBoundsFormulaWithNonZeroBounds) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  wire o, a, b;\n"
      "  and g[3:7](o, a, b);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(design->top_modules[0]->assigns.size(), 5u);
}

TEST(GateArrayElaboration, EqualBoundsSingleInstance) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  wire o, a, b;\n"
      "  and g[5:5](o, a, b);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(design->top_modules[0]->assigns.size(), 1u);
}

TEST(GateArrayElaboration, NoRangeSingleInstanceProducesOneAssign) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  wire o, a, b;\n"
      "  and g1(o, a, b);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules.size(), 1u);
  auto* mod = design->top_modules[0];
  EXPECT_EQ(mod->assigns.size(), 1u);
}

TEST(GateArrayElaboration, ReversedBoundsAcceptedByElaborator) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  wire o, a, b;\n"
      "  and g[7:0](o, a, b);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(GateArrayElaboration, ArrayWidthTerminalConnectsPerInstance) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  wire [4:0] o;\n"
      "  wire [4:0] a;\n"
      "  wire [4:0] b;\n"
      "  and g[3:7](o, a, b);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(design->top_modules[0]->assigns.size(), 5u);
}

TEST(GateArrayElaboration, NonConstantRangeBoundIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  wire o, a, b;\n"
      "  reg [3:0] r;\n"
      "  and g[r:0](o, a, b);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "gate, switch or primitive instance range bound is not a constant", 4,
      "28.3.5"));
}

TEST(GateArrayElaboration, NonConstantRightRangeBoundIsError) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  wire o, a, b;\n"
      "  reg [3:0] r;\n"
      "  and g[0:r](o, a, b);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "gate, switch or primitive instance range bound is not a constant", 4,
      "28.3.5"));
}

TEST(GateArrayElaboration, ParameterTypedRangeBoundIsAccepted) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter N = 7;\n"
      "  wire o, a, b;\n"
      "  and g[0:N](o, a, b);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ModuleInstanceArrayElaboration, RangeExpandsToInstanceCount) {
  ElabFixture f;
  auto* design = Elaborate(
      "module child; endmodule\n"
      "module top;\n"
      "  child c0 [3:0] ();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(design->top_modules[0]->children.size(), 4u);
}

TEST(ModuleInstanceArrayElaboration, ReusedArrayInstanceNameRejected) {
  ElabFixture f;
  Elaborate(
      "module child; endmodule\n"
      "module top;\n"
      "  child u [0:3] ();\n"
      "  child u [4:7] ();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 'u'", 4, "23.9"));
}

TEST(ModuleInstanceArrayElaboration, ParameterBoundExpandsToInstanceCount) {
  ElabFixture f;
  auto* design = Elaborate(
      "module child; endmodule\n"
      "module top;\n"
      "  parameter int N = 3;\n"
      "  child c0 [N:0] ();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(design->top_modules[0]->children.size(), 4u);
}

TEST(ModuleInstanceArrayElaboration, NonConstantRangeBoundRejected) {
  ElabFixture f;
  Elaborate(
      "module child; endmodule\n"
      "module top;\n"
      "  reg [3:0] r;\n"
      "  child c0 [r:0] ();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "instance array range bound must be a constant", 4,
                            "28.3.5"));
}

TEST(GateArrayElaboration, AnArrayNameReusedInAnotherDeclarationIsRejected) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  wire [1:0] o, a, b;\n"
      "  and t[0:1] (o, a, b);\n"
      "  or t[2:3] (o, a, b);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 't'", 4, "23.9"));
}

TEST(GateArrayElaboration, TwoArraysWithTheirOwnNamesAreAccepted) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  wire [1:0] o, a, b;\n"
      "  and t[0:1] (o, a, b);\n"
      "  or u[2:3] (o, a, b);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(ModuleInstanceArrayElaboration, ANonConstantDimensionIsRejectedAnywhere) {
  ElabFixture f;
  Elaborate(
      "module sub; endmodule\n"
      "interface ifc; endinterface\n"
      "program prg; endprogram\n"
      "module top;\n"
      "  parameter N = 2;\n"
      "  int v = 2;\n"
      "  sub a[v]();\n"
      "  sub b[$urandom]();\n"
      "  sub c[2][v]();\n"
      "  sub d[0:1][0:v]();\n"
      "  sub e[v:0]();\n"
      "  ifc i[v]();\n"
      "  prg p[v]();\n"
      "  sub g[N]();\n"
      "  sub h[2][N]();\n"
      "  sub j[0:1][0:N]();\n"
      "  ifc k[N]();\n"
      "  prg q[N]();\n"
      "endmodule\n",
      f, "top");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "instance array range bound must be a constant expression",
                 {7, 8, 9, 10, 11, 12, 13}, "28.3.5");
  ExpectNoErrorOn(f.diag.Diagnostics(), {14, 15, 16, 17, 18});
  EXPECT_TRUE(f.has_errors);
}

TEST(ModuleInstanceArrayElaboration, EveryConstantDimensionMultipliesTheCount) {
  ElabFixture f;
  auto* design = Elaborate(
      "module sub; endmodule\n"
      "interface ifc; endinterface\n"
      "program prg; endprogram\n"
      "module top;\n"
      "  parameter N = 2;\n"
      "  sub g[N]();\n"
      "  sub h[2][N]();\n"
      "  sub j[0:1][0:N]();\n"
      "  ifc k[N]();\n"
      "  prg q[N]();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(design->top_modules[0]->children.size(), 2U + 4U + 6U + 2U + 2U);
}

TEST(ModuleInstanceArrayElaboration, ASizeBelowOneIsRejected) {
  ElabFixture f;
  Elaborate(
      "module sub; endmodule\n"
      "module top;\n"
      "  sub a[0]();\n"
      "  sub b[-1]();\n"
      "  sub c[2][0]();\n"
      "  sub d[1]();\n"
      "endmodule\n",
      f, "top");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "instance array size must be a positive integer", {3, 4, 5},
                 "7.4.2");
  ExpectNoErrorOn(f.diag.Diagnostics(), {6});
  EXPECT_TRUE(f.has_errors);
}

}  // namespace
