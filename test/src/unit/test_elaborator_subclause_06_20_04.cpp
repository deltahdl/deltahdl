#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "fixture_simulator.h"
#include "helpers_param_value.h"
#include "helpers_param_value_assignability.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

TEST(LocalparamElaboration, ParameterAndLocalparamCoexist) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter int WIDTH = 8;\n"
      "  localparam int DEPTH = 16;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  bool found_width = false, found_depth = false;
  for (const auto& p : mod->params) {
    if (p.name == "WIDTH") {
      EXPECT_EQ(p.resolved_value, 8);
      EXPECT_FALSE(p.is_localparam);
      found_width = true;
    }
    if (p.name == "DEPTH") {
      EXPECT_EQ(p.resolved_value, 16);
      EXPECT_TRUE(p.is_localparam);
      found_depth = true;
    }
  }
  EXPECT_TRUE(found_width);
  EXPECT_TRUE(found_depth);
}

TEST(LocalparamElaboration, LocalparamDerivedFromParameter) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter int WIDTH = 8;\n"
      "  localparam int DOUBLE = WIDTH * 2;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  bool found = false;
  for (const auto& p : mod->params) {
    if (p.name == "DOUBLE") {
      EXPECT_TRUE(p.is_resolved);
      EXPECT_EQ(p.resolved_value, 16);
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

TEST(LocalparamElaboration, ImplicitTypeLocalparamResolvesValue) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  localparam X = 42;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  bool found = false;
  for (auto& p : mod->params) {
    if (p.name == "X") {
      found = true;
      EXPECT_TRUE(p.is_localparam);
      EXPECT_TRUE(p.is_resolved);
      EXPECT_EQ(p.resolved_value, 42);
    }
  }
  EXPECT_TRUE(found);
}

TEST(LocalparamElaboration, DefparamOnLocalparamIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module child;\n"
      "  localparam int WIDTH = 4;\n"
      "endmodule\n"
      "module top;\n"
      "  child u0();\n"
      "  defparam u0.WIDTH = 16;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "defparam cannot override a local parameter", 6,
                            "23.10.1"));
}

TEST(LocalparamElaboration, NamedInstanceOverrideOfLocalparamIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module child #(localparam int LP = 4)();\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.LP(9)) u0();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "module 'child' has no parameter 'LP'", 4,
                            "23.10.2.2"));
}

TEST(LocalparamElaboration, PositionalInstanceOverrideOfLocalparamIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module child #(localparam int LP = 4)();\n"
      "endmodule\n"
      "module top;\n"
      "  child #(9) u0();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "too many positional parameter overrides for module 'child'", 4,
      "23.10.2.1"));
}

TEST(LocalparamElaboration, LocalparamFollowsOverriddenParameter) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter int W = 8);\n"
      "  localparam int W2 = W * 2;\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.W(16)) u0();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* top = design->top_modules[0];
  ASSERT_FALSE(top->children.empty());
  auto* child = top->children[0].resolved;
  ASSERT_NE(child, nullptr);
  bool found = false;
  for (const auto& p : child->params) {
    if (p.name == "W2") {
      found = true;
      EXPECT_TRUE(p.is_localparam);
      EXPECT_TRUE(p.is_resolved);
      EXPECT_EQ(p.resolved_value, 32);
    }
  }
  EXPECT_TRUE(found);
}

TEST(LocalparamElaboration, LocalparamFollowsDefparamModifiedParameter) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter int W = 8);\n"
      "  localparam int W2 = W * 2;\n"
      "endmodule\n"
      "module top;\n"
      "  child u0();\n"
      "  defparam u0.W = 16;\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* child = design->top_modules[0]->children[0].resolved;
  ASSERT_NE(child, nullptr);
  bool found = false;
  for (const auto& p : child->params) {
    if (p.name == "W2") {
      found = true;
      EXPECT_TRUE(p.is_localparam);
      EXPECT_TRUE(p.is_resolved);
      EXPECT_EQ(p.resolved_value, 32);
    }
  }
  EXPECT_TRUE(found);
}

TEST(LocalparamElaboration, StickyLocalparamPortRejectsInstanceOverride) {
  ElabFixture f;
  ElaborateSrc(
      "module child #(parameter int A = 1, localparam int B = 2, int C = "
      "3)();\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.C(9)) u0();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "module 'child' has no parameter 'C'", 4,
                            "23.10.2.2"));
}

TEST(LocalparamElaboration, NonConstantIdentifierInitializerIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int v;\n"
      "  localparam int N = v;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'N' initializer is not a constant expression", 3, "6.20.4"));
}

TEST(LocalparamElaboration, NonConstantBinaryInitializerIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int v;\n"
      "  localparam int N = v + 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'N' initializer is not a constant expression", 3, "6.20.4"));
}

TEST(LocalparamElaboration, SpecializationOverrideThatDoesNotFoldIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int P = 1);\n"
      "endclass\n"
      "module m;\n"
      "  int v;\n"
      "  localparam int N = C#(v)::P;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'N' initializer is not a constant expression", 5, "6.20.4"));
}

TEST(LocalparamElaboration, ConstantIdentifierInitializerIsAccepted) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  localparam int K = 4;\n"
      "  localparam int N = K;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LocalparamElaboration, NonConstantInitializerInAGenerateBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int v;\n"
      "  if (1) begin\n"
      "    localparam int N = v;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'N' initializer is not a constant expression", 4, "6.20.4"));
}

TEST(LocalparamElaboration,
     NonConstantInitializerInAGenerateElseArmIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int v;\n"
      "  if (0) begin\n"
      "    localparam int A = 1;\n"
      "  end else begin\n"
      "    localparam int B = v;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'B' initializer is not a constant expression", 6, "6.20.4"));
}

TEST(LocalparamElaboration,
     NonConstantInitializerInAGenerateCaseArmIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int v;\n"
      "  localparam int S = 0;\n"
      "  case (S)\n"
      "    0: begin\n"
      "      localparam int N = v;\n"
      "    end\n"
      "  endcase\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'N' initializer is not a constant expression", 6, "6.20.4"));
}

TEST(LocalparamElaboration, NonConstantInitializerInAPackageIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  int v;\n"
      "  localparam int N = v;\n"
      "endpackage\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'N' initializer is not a constant expression", 3, "6.20.4"));
}

TEST(LocalparamElaboration,
     NonConstantPackageParameterIsReportedAsALocalparam) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  int v;\n"
      "  parameter int N = v;\n"
      "endpackage\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'N' initializer is not a constant expression", 3, "6.20.4"));
}

TEST(LocalparamElaboration,
     NonConstantInitializerAtCompilationUnitScopeIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "int v;\n"
      "localparam int N = v;\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'N' initializer is not a constant expression", 2, "6.20.4"));
}

TEST(LocalparamElaboration, ConstantInitializerInAGenerateBlockIsAccepted) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  if (1) begin\n"
      "    localparam int K = 4;\n"
      "    localparam int N = K + 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LocalparamElaboration,
     GenerateBlockLocalparamFoldsAnEnumConstantOfItsOwnBlock) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  if (1) begin : g\n"
      "    typedef enum { A = 3, B = 5 } e_t;\n"
      "    localparam int X = B;\n"
      "    if (1) begin : h\n"
      "      localparam int Y = A | B;\n"
      "    end\n"
      "  end\n"
      "  case (1)\n"
      "    1: begin : c\n"
      "      enum { C = 2, D = 9 } v;\n"
      "      localparam int Z = D;\n"
      "    end\n"
      "  endcase\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* x = FindParam(design, "m", "X");
  ASSERT_NE(x, nullptr);
  EXPECT_EQ(x->resolved_value, 5);
  const auto* y = FindParam(design, "m", "Y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->resolved_value, 7);
  const auto* z = FindParam(design, "m", "Z");
  ASSERT_NE(z, nullptr);
  EXPECT_EQ(z->resolved_value, 9);
}

TEST(LocalparamElaboration,
     EnumConstantOfItsOwnBlockIsAcceptedInEveryGenerateArm) {
  const char* const kSources[] = {
      "module m;\n  if (0) begin\n  end else begin\n"
      "    typedef enum { A, B } e_t;\n    localparam int N = B;\n"
      "  end\nendmodule\n",
      "module m;\n  for (genvar i = 0; i < 1; i++) begin : b\n"
      "    enum { A, B } v;\n    localparam int N = B + i;\n"
      "  end\nendmodule\n",
      "module m;\n  localparam int S = 0;\n  case (S)\n    0: begin\n"
      "      typedef enum { A, B } e_t;\n      localparam e_t N = B;\n"
      "    end\n  endcase\nendmodule\n",
  };
  ExpectEachAccepted(kSources);
}

TEST(LocalparamElaboration, GenvarInitializerInAGenerateLoopIsAccepted) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  genvar g;\n"
      "  for (g = 0; g < 2; g = g + 1) begin : b\n"
      "    localparam int L = g + 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LocalparamElaboration, PackageLocalparamReadingAnEarlierOneIsAccepted) {
  ElabFixture f;
  auto* design = Elaborate(
      "package p;\n"
      "  localparam int K = 4;\n"
      "  localparam int N = K + 1;\n"
      "endpackage\n"
      "module m;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LocalparamElaboration,
     PackageParameterOringMembersOfAPackageEnumIsAccepted) {
  ElabFixture f;
  auto* design = Elaborate(
      "package p;\n"
      "  typedef bit [7:0] flag_t;\n"
      "  typedef enum flag_t {\n"
      "    DEEP = (1 << 4), SHALLOW = (1 << 5), REFERENCE = (1 << 6)\n"
      "  } policy_e;\n"
      "  parameter RECURSION = (DEEP | SHALLOW | REFERENCE);\n"
      "endpackage\n"
      "module m;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LocalparamElaboration,
     PackageParameterTypedByAPackageEnumTakingAMemberIsAccepted) {
  ElabFixture f;
  auto* design = Elaborate(
      "package p;\n"
      "  typedef enum {\n"
      "    UNINITIALIZED, PRE_INIT, INITIALIZING, INITIALIZED, ABORTED\n"
      "  } state_e;\n"
      "  parameter state_e POST_INIT = INITIALIZED;\n"
      "endpackage\n"
      "module m;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LocalparamElaboration,
     PackageParameterReadingAMemberOfABareEnumDeclarationIsAccepted) {
  ElabFixture f;
  auto* design = Elaborate(
      "package p;\n"
      "  enum { LOW = 2, HIGH = 9 } level;\n"
      "  parameter int TOP = HIGH;\n"
      "endpackage\n"
      "module m;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LocalparamElaboration, ModuleLocalparamOringItsOwnEnumMembersFolds) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  typedef enum { RED = 3, GREEN = 5 } color_t;\n"
      "  localparam int X = RED | GREEN;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* x = FindParam(design, "m", "X");
  ASSERT_NE(x, nullptr);
  EXPECT_TRUE(x->is_resolved);
  EXPECT_EQ(x->resolved_value, 7);
}

TEST(LocalparamElaboration,
     CompilationUnitLocalparamOringEnumMembersFoldsAndIsAccepted) {
  ElabFixture f;
  auto* design = Elaborate(
      "typedef enum { RED = 3, GREEN = 5 } color_t;\n"
      "localparam int X = RED | GREEN;\n"
      "module m;\n"
      "  localparam int Y = X;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* y = FindParam(design, "m", "Y");
  ASSERT_NE(y, nullptr);
  EXPECT_TRUE(y->is_resolved);
  EXPECT_EQ(y->resolved_value, 7);
}

TEST(LocalparamElaboration, CompilationUnitParameterFromAPackageParameter) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  parameter int P = 4;\n"
      "endpackage\n"
      "parameter int X = p::P;\n"
      "module m;\n"
      "  localparam int Q = X;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "Q"), 4);
}

TEST(LocalparamElaboration, LocalGroupEndsAtTheNextParameterKeyword) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module child #(parameter int A = 1, localparam int B = 2,\n"
                 "               int C = 3, parameter int D = 4) ();\n"
                 "  initial $display(\"%0d %0d %0d %0d\", A, B, C, D);\n"
                 "endmodule\n"
                 "module top; child #(.D(9)) u(); endmodule\n",
                 f),
      "1 2 3 9\n");
}

TEST(LocalparamElaboration, TypeParameterInALocalGroupRejectsAnOverride) {
  ElabFixture f;
  ElaborateSrc(
      "module m #(localparam int B = 2, type T = int) (); T x;\n"
      "endmodule\n"
      "module top; m #(.T(byte)) u(); endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "module 'm' has no parameter 'T'", 3, "23.10.2.2"));
}

TEST(LocalparamElaboration, TypeParameterInALocalGroupKeepsItsDefault) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m #(localparam int B = 2, type T = int) (); T x;\n"
                 "endmodule\n"
                 "module top;\n"
                 "  m u();\n"
                 "  initial $display(\"%0d\", $bits(u.x));\n"
                 "endmodule\n",
                 f),
      "32\n");
}

TEST(LocalparamElaboration, SpecializationNamingAClassLocalparamIsRejected) {
  const char* const kSources[] = {
      "class C #(int P = 1, localparam int L = 2);\n"
      "endclass\n"
      "module top;\n"
      "  C #(.L(3)) h;\n"
      "endmodule\n",
      "class C #(int P = 1);\n"
      "  localparam int L = 2;\n"
      "endclass\n"
      "module top;  C #(.L(3)) h;\n"
      "endmodule\n",
  };
  for (const char* src : kSources) {
    ElabFixture f;
    ElaborateSrc(src, f, "top");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "class 'C' has no parameter 'L'", 4,
                              "23.10.2.2"));
  }
}

TEST(LocalparamElaboration, OrderedSpecializationPassesOverAClassLocalparam) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int P = 1, localparam int L = 2);\n"
      "endclass\n"
      "module top;\n"
      "  C #(3, 4) h;\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "too many positional parameter overrides for "
                            "class 'C': 2 provided, 1 allowed",
                            4, "23.10.2.1"));
}

TEST(LocalparamElaboration, SpecializationNamingTheClassParameterIsAccepted) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C #(int P = 1, localparam int L = 2, parameter int Q = 3);\n"
      "endclass\n"
      "module top;\n"
      "  C #(.P(3)) h;\n"
      "  C #(3) o;\n"
      "  C #(3, 4) q;\n"
      "  C #(.Q(4)) n;\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LocalparamElaboration, InterfaceLocalparamTakesNoInstanceOverride) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc #(parameter int W = 1);\n"
      "  localparam int L = 2;\n"
      "endinterface\n"
      "interface jfc #(localparam int L = 2);\n"
      "endinterface\n"
      "module top;\n"
      "  ifc #(.L(3)) i();\n"
      "  jfc #(.L(3)) j();\n"
      "  jfc #(3) k();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "module 'ifc' has no parameter 'L'", 7,
                            "23.10.2.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "module 'jfc' has no parameter 'L'", 8,
                            "23.10.2.2"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "too many positional parameter overrides for module 'jfc'",
                    9, "23.10.2.1"));
}

TEST(LocalparamElaboration, InterfaceParameterBesideALocalparamIsOverridable) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "interface ifc #(parameter int W = 1);\n"
      "  localparam int L = 2;\n"
      "endinterface\n"
      "module top;\n"
      "  ifc #(.W(3)) i();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* w = FindParam(design, "ifc", "W");
  ASSERT_NE(w, nullptr);
  EXPECT_EQ(w->resolved_value, 3);
}

constexpr const char kGenerateBlockParameters[] =
    "module c;\n"
    "  if (1) begin : g\n"
    "    parameter int P = 1;\n"
    "    localparam int L = 2;\n"
    "    if (1) begin : h\n"
    "      parameter int H = 3;\n"
    "    end\n"
    "  end\n"
    "  for (genvar i = 0; i < 2; i++) begin : l\n"
    "    parameter int P = i;\n"
    "  end\n"
    "  case (1)\n"
    "    1: begin : k\n"
    "      parameter int P = 4;\n"
    "    end\n"
    "  endcase\n"
    "  parameter int Q = 5;\n"
    "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d %0d\", g.P, g.L, g.h.H,\n"
    "                      l[0].P, l[1].P, k.P, Q);\n";

void ExpectLocalToItsGenerateBlock(const std::string& rest) {
  SCOPED_TRACE(rest);
  ElabFixture f;
  const std::string kSource = kGenerateBlockParameters + rest;
  ElaborateSrc(kSource, f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "defparam cannot override a local parameter",
                            LineHolding(kSource, "defparam"), "23.10.1"));
}

TEST(LocalparamElaboration, DefparamOfAGenerateBlockParameterIsRejected) {
  for (const char* target :
       {"u.g.P", "u.g.L", "u.g.h.H", "u.l[1].P", "u.k.P", "top.u.g.P"}) {
    ExpectLocalToItsGenerateBlock(std::string("endmodule\n"
                                              "module top;\n"
                                              "  c u();\n"
                                              "  defparam ") +
                                  target +
                                  " = 9;\n"
                                  "endmodule\n");
  }
}

TEST(LocalparamElaboration,
     DefparamOfAGenerateBlockParameterOfItsOwnModuleIsRejected) {
  for (const char* target : {"g.P", "g.L", "g.h.H", "l[1].P", "k.P"}) {
    ExpectLocalToItsGenerateBlock(std::string("  defparam ") + target +
                                  " = 9;\n"
                                  "endmodule\n"
                                  "module top;\n"
                                  "  c u();\n"
                                  "endmodule\n");
  }
}

TEST(LocalparamElaboration,
     DefparamInAGenerateBlockOfAParameterOfABlockWithinItIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  if (1) begin : g\n"
      "    if (1) begin : h\n"
      "      parameter int P = 1;\n"
      "    end\n"
      "    defparam h.P = 2;\n"
      "  end\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "defparam cannot override a local parameter", 6,
                            "23.10.1"));
}

TEST(LocalparamElaboration,
     DefparamOfAModuleParameterBesideGenerateBlocksIsApplied) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::string(kGenerateBlockParameters) + "endmodule\n"
                                                         "module top;\n"
                                                         "  c u();\n"
                                                         "  defparam u.Q = 9;\n"
                                                         "endmodule\n",
                 f),
      "1 2 3 0 1 4 9\n");
}

TEST(LocalparamElaboration,
     AnAssociativeParameterReadAtAVariableKeyIsReportedBesideAConstantKey) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter int AI [int] = '{3: 8};\n"
      "  parameter int AS [string] = '{\"b\": 7};\n"
      "  int v;\n"
      "  string s;\n"
      "  localparam int N = AI[v];\n"
      "  localparam int M = AS[s];\n"
      "  localparam int K = AI[3] + AS[\"b\"];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'N' initializer is not a constant expression", 6, "6.20.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'M' initializer is not a constant expression", 7, "6.20.4"));
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'K' initializer is not a constant expression", 8, "6.20.4"));
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "K"), 15);
}

TEST(LocalparamElaboration,
     AnAssociativeParameterReadAtAVariableKeyIsReportedInEachScope) {
  const std::string kItems =
      "  parameter int AI [int] = '{3: 8};\n"
      "  parameter int AS [string] = '{\"b\": 7};\n"
      "  int v;\n"
      "  string s;\n"
      "  localparam int N = AI[v];\n"
      "  localparam int M = AS[s];\n"
      "  localparam int K = AI[3] + AS[\"b\"];\n";
  const std::string kPlaces[] = {
      "module m;\n  if (1) begin : g\n" + kItems + "  end\nendmodule\n",
      "interface ifc;\n" + kItems +
          "endinterface\nmodule m;\n  ifc i();\nendmodule\n",
      "program pr;\n" + kItems +
          "endprogram\nmodule m;\n  pr p();\nendmodule\n",
      "package pk;\n" + kItems + "endpackage\nmodule m;\nendmodule\n",
      kItems + "module m;\nendmodule\n",
  };
  for (const std::string& src : kPlaces) {
    ElabFixture f;
    ElaborateSrc(src, f);
    const auto& diags = f.diag.Diagnostics();
    EXPECT_TRUE(ReportedError(
        diags, "localparam 'N' initializer is not a constant expression",
        LineHolding(src, "int N"), "6.20.4"))
        << src;
    EXPECT_TRUE(ReportedError(
        diags, "localparam 'M' initializer is not a constant expression",
        LineHolding(src, "int M"), "6.20.4"))
        << src;
    EXPECT_FALSE(ReportedError(
        diags, "localparam 'K' initializer is not a constant expression",
        LineHolding(src, "int K"), "6.20.4"))
        << src;
  }
}

TEST(LocalparamElaboration, AConstructorIsNoConstantExpression) {
  const std::string kItems =
      "  localparam C H = new;\n"
      "  localparam C K = new(3);\n"
      "  localparam C Z = null;\n";
  const std::string kClass =
      "class C;\n"
      "  int n;\n"
      "  function new(int v = 0); n = v; endfunction\n"
      "endclass\n";
  const std::string kPlaces[] = {
      kClass + "module m;\n" + kItems + "endmodule\n",
      kClass + "module m;\n  if (1) begin : g\n" + kItems +
          "  end\nendmodule\n",
      "package pk;\n" + kClass + kItems + "endpackage\nmodule m;\nendmodule\n",
      kClass + kItems + "module m;\nendmodule\n",
  };
  for (const std::string& src : kPlaces) {
    ElabFixture f;
    ElaborateSrc(src, f);
    const auto& diags = f.diag.Diagnostics();
    EXPECT_TRUE(ReportedError(
        diags, "localparam 'H' initializer is not a constant expression",
        LineHolding(src, "C H"), "6.20.4"))
        << src;
    EXPECT_TRUE(ReportedError(
        diags, "localparam 'K' initializer is not a constant expression",
        LineHolding(src, "C K"), "6.20.4"))
        << src;
    EXPECT_FALSE(ReportedError(
        diags, "localparam 'Z' initializer is not a constant expression",
        LineHolding(src, "C Z"), "6.20.4"))
        << src;
  }
}

TEST(LocalparamElaboration, AShallowCopyIsNoConstantExpression) {
  const std::string kSrc =
      "class C; int n; endclass\n"
      "module m #(parameter C Q = new);\n"
      "  localparam C H = null;\n"
      "  parameter C K = new H;\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags,
                            "parameter 'Q' value is not a constant expression",
                            LineHolding(kSrc, "C Q"), "6.20.2"));
  EXPECT_TRUE(ReportedError(diags,
                            "parameter 'K' value is not a constant expression",
                            LineHolding(kSrc, "C K"), "6.20.2"));
}

}  // namespace
