#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_net_body_places.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ContAssignStatementElaboration, MultipleContAssigns) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  wire a, b, c, d;\n"
      "  assign a = b, c = d;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->assigns.size(), 2u);
}

TEST(ContAssignStatementElaboration, VarWithInitializerAndContAssignErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic v = 1'b0;\n"
      "  assign v = 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' has both an initializer and a continuous assignment", 3,
      "10.3.2"));
}

TEST(ContAssignStatementElaboration,
     StructVarWithInitializerAndMemberContAssignErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  typedef struct packed { logic a; logic b; } s_t;\n"
      "  s_t s = '0;\n"
      "  logic x;\n"
      "  assign s.a = x;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 's' has both an initializer and a continuous assignment", 5,
      "10.3.2"));
}

TEST(ContAssignStatementElaboration,
     VarWithoutInitializerAndContAssignSucceeds) {
  ElabFixture f;
  auto* design = Elaborate(
      "module t;\n"
      "  logic v;\n"
      "  assign v = 1'b1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration, NetAllowsMultipleContAssigns) {
  ElabFixture f;
  auto* design = Elaborate(
      "module t;\n"
      "  wire w;\n"
      "  assign w = 1'b0;\n"
      "  assign w = 1'b1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration, VarMultipleContAssignsErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic v;\n"
      "  assign v = 1'b0;\n"
      "  assign v = 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments to 'v'", 4,
                            "6.5"));
}

TEST(ContAssignStatementElaboration, NettypeLhsWithSelectErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  nettype logic mytype;\n"
      "  mytype n;\n"
      "  assign n[0] = 1'b0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a continuous assignment to a net of a user-defined nettype drives the "
      "whole net and cannot index or select into it",
      4, "10.3.2"));
}

TEST(ContAssignStatementElaboration, NettypeLhsWithPartSelectErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  nettype logic [7:0] mytype;\n"
      "  mytype n;\n"
      "  assign n[3:0] = 4'h0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a continuous assignment to a net of a user-defined nettype drives the "
      "whole net and cannot index or select into it",
      4, "10.3.2"));
}

TEST(ContAssignStatementElaboration, NettypeLhsWithoutSelectSucceeds) {
  ElabFixture f;
  auto* design = Elaborate(
      "module t;\n"
      "  nettype logic mytype;\n"
      "  mytype n;\n"
      "  assign n = 1'b0;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration,
     ContAssignToImplicitlyDeclaredNetSucceeds) {
  ElabFixture f;
  auto* design = Elaborate(
      "module t;\n"
      "  assign w = 1'b1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration, VarContAndProceduralAssignErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic v;\n"
      "  assign v = 1'b0;\n"
      "  initial v = 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' has both continuous and procedural assignments", 3, "6.5"));
}

TEST(ContAssignStatementElaboration, ModuleWithContinuousAssignElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, b;\n"
      "  assign b = a;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_FALSE(design->top_modules[0]->assigns.empty());
}

TEST(ContAssignStatementElaboration, ContAssignInInterfaceElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "interface ifc;\n"
      "  logic a;\n"
      "  wire b;\n"
      "  assign b = a;\n"
      "endinterface\n",
      f, "ifc");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration, VarContAssignAndNonblockingErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic v;\n"
      "  assign v = 1'b0;\n"
      "  always @(*) v <= 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' has both continuous and procedural assignments", 3, "6.5"));
}

TEST(ContAssignStatementElaboration, NetDeclAssignAndContAssignAllowed) {
  ElabFixture f;
  auto* design = Elaborate(
      "module t;\n"
      "  wire w = 1'b0;\n"
      "  assign w = 1'b1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration, NetDrivenByOutputAndContAssignAllowed) {
  ElabFixture f;
  auto* design = Elaborate(
      "module child(output logic y);\n"
      "endmodule\n"
      "module t;\n"
      "  wire w;\n"
      "  assign w = 1'b0;\n"
      "  child c(.y(w));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration, NettypeLhsWithMemberAccessErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  nettype logic mytype;\n"
      "  mytype n;\n"
      "  assign n.a = 1'b0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a continuous assignment to a net of a user-defined nettype drives the "
      "whole net and cannot index or select into it",
      4, "10.3.2"));
}

TEST(ContAssignStatementElaboration, VarMultipleOutputPortsErrors) {
  ElabFixture f;
  Elaborate(
      "module child(output logic y);\n"
      "endmodule\n"
      "module t;\n"
      "  logic v;\n"
      "  child c1(.y(v));\n"
      "  child c2(.y(v));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by multiple outputs", 6,
                            "23.3.3.2"));
}

TEST(ContAssignStatementElaboration, VarOutputPortWithInitializerErrors) {
  ElabFixture f;
  Elaborate(
      "module child(output logic y);\n"
      "endmodule\n"
      "module t;\n"
      "  logic v = 1'b0;\n"
      "  child c(.y(v));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' driven by output port has an initializer", 5, "6.5"));
}

TEST(ContAssignStatementElaboration, VarContAssignAndOutputPortErrors) {
  ElabFixture f;
  Elaborate(
      "module child(output logic y);\n"
      "endmodule\n"
      "module t;\n"
      "  logic v;\n"
      "  assign v = 1'b0;\n"
      "  child c(.y(v));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' driven by both output port and continuous assignment", 6,
      "6.5"));
}

TEST(ContAssignStatementElaboration, VarOutputPortWithProceduralAssignErrors) {
  ElabFixture f;
  Elaborate(
      "module child(output logic y);\n"
      "endmodule\n"
      "module t;\n"
      "  logic v;\n"
      "  child c(.y(v));\n"
      "  initial v = 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' driven by output port has procedural assignments", 5,
      "6.5"));
}

TEST(ContAssignStatementElaboration, VarOutputPortWithNonblockingErrors) {
  ElabFixture f;
  Elaborate(
      "module child(output logic y);\n"
      "endmodule\n"
      "module t;\n"
      "  logic v;\n"
      "  child c(.y(v));\n"
      "  always @(*) v <= 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' driven by output port has procedural assignments", 5,
      "6.5"));
}

TEST(ContAssignStatementElaboration, VarInitializerAndContAssignNames10_3_2) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic v = 1'b0;\n"
      "  assign v = 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' has both an initializer and a continuous", 3, "10.3.2"));
}

TEST(ContAssignStatementElaboration,
     ConstantIndexedPartSelectTargetsElaborate) {
  ElabFixture f;
  auto* design = Elaborate(
      "module t;\n"
      "  parameter P = 5;\n"
      "  tri [7:0] a, b;\n"
      "  assign a[1 -: 4] = 4'b0011;\n"
      "  assign b[P +: 2] = 2'b10;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration,
     VariableBaseIndexedPartSelectTargetErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic [2:0] i;\n"
      "  tri [7:0] c;\n"
      "  assign c[i +: 2] = 2'b11;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "continuous assignment left-hand side requires a "
                            "constant select expression",
                            4, "10.3.2"));
}

TEST(ContAssignStatementElaboration, NestedNonConstantSelectErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic [1:0] i;\n"
      "  wire [3:0] w [4];\n"
      "  assign w[i][0] = 1'b1;\n"
      "  assign w[0][i -: 1] = 1'b1;\n"
      "endmodule\n",
      f);
  for (uint32_t line : {4u, 5u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "continuous assignment left-hand side requires "
                              "a constant select expression",
                              line, "10.3.2"));
  }
}

TEST(ContAssignStatementElaboration, StrengthAndDelay3OnVariableSelectErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic [3:0] v; logic a, b;\n"
      "  assign (strong0, weak1) v[0] = a;\n"
      "  assign #(1,2) v[1] = a;\n"
      "  assign #(1,2) {b, v[2]} = 2'b0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "drive strength not allowed on continuous "
                            "assignment to a variable",
                            3, "10.3.4"));
  for (uint32_t line : {4u, 5u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "multiple delays not allowed on continuous "
                              "assignment to a variable",
                              line, "10.3.3"));
  }
}

TEST(ContAssignStatementElaboration, SelectAndConcatenationTargetsAreDrivers) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic a, b, c, x;\n"
      "  logic [3:0] v = 4'h0;\n"
      "  assign v[0] = x;\n"
      "  assign {a, b} = 2'b10;\n"
      "  assign {c, a} = 2'b01;\n"
      "  initial b = 0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' has both an initializer and a "
                            "continuous assignment",
                            4, "10.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments to 'a'", 6,
                            "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'b' has both continuous and procedural "
                            "assignments",
                            5, "6.5"));
}

TEST(ContAssignStatementElaboration, PrimitiveOutputIsVariableDriver) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic x, y, z, u, v;\n"
      "  logic w = 1'b0;\n"
      "  buf g1(y, z, x);\n"
      "  initial y = 0;\n"
      "  assign z = 1'b1;\n"
      "  and g2(w, x, x);\n"
      "  not g3(u, x);\n"
      "  not g4(u, v);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'y' has both continuous and procedural "
                            "assignments",
                            4, "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments to 'z'", 6,
                            "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'w' has both an initializer and a "
                            "primitive output driving it",
                            7, "10.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'u' is driven by more than one "
                            "continuous assignment or primitive output",
                            9, "10.3.2"));
}

TEST(ContAssignStatementElaboration, NettypeArrayElementTargetSucceeds) {
  ElabFixture f;
  auto* design = Elaborate(
      "module t;\n"
      "  nettype logic T;\n"
      "  T n[3];\n"
      "  assign n[1] = 1'b0;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration, NettypeArrayElementSelectErrors) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  nettype logic [1:0] T2;\n"
      "  T2 p[2];\n"
      "  assign p[1][0] = 1'b0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a continuous assignment to a net of a user-defined nettype drives the "
      "whole net and cannot index or select into it",
      4, "10.3.2"));
}

TEST(ContAssignStatementElaboration, BlockDriverOfAnInitializedModuleVariable) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  logic w = 1'b0;\n"
      "  logic g = 1'b0;\n"
      "  if (1) begin : a\n"
      "    assign w = 1'b1;\n"
      "    buf b1(g, 1'b1);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'w' has both an initializer and a "
                            "continuous assignment",
                            5, "10.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'g' has both an initializer and a "
                            "primitive output driving it",
                            6, "10.3.2"));
}

TEST(ContAssignStatementElaboration, InitializerAndDriverInTwoScopesAreApart) {
  ElabFixture f;
  auto* design = Elaborate(
      "module t;\n"
      "  logic m = 1'b0;\n"
      "  if (1) begin : a\n"
      "    logic w = 1'b0, g = 1'b0;\n"
      "  end\n"
      "  if (1) begin : b\n"
      "    logic w, g, m;\n"
      "    assign w = 1'b1;\n"
      "    buf b1(g, 1'b1);\n"
      "    assign m = 1'b1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ContAssignStatementElaboration,
     VariableDeclaredAfterItsContAssignIsError) {
  for (const char* src :
       {"module m;\n  assign v = 1'b1;\n  logic v;\nendmodule\n",
        "interface m;\n  assign v = 1'b1;\n  logic v;\n"
        "endinterface\nmodule top;\n  m u();\nendmodule\n",
        "program m;\n  assign v = 1'b1;\n  logic v;\n"
        "endprogram\n"}) {
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), "redeclaration of 'v'", 3, "6.5"))
        << src;
  }
}

TEST(ContAssignStatementElaboration,
     VariableDeclaredAfterItsContAssignInAGenerateBlockIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  if (1) begin : g\n"
      "    assign v = 1'b1;\n"
      "    logic v;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 'v'", 4, "6.5"));
}

TEST(ContAssignStatementElaboration,
     VariableDeclaredBeforeItsContAssignIsValid) {
  for (const char* src :
       {"module m;\n  logic v;\n  logic [1:0] s;\n  assign v = 1'b1;\n"
        "  assign s[0] = 1'b1;\nendmodule\n",
        "interface m;\n  logic v;\n  assign v = 1'b1;\nendinterface\n"
        "module top;\n  m u();\nendmodule\n",
        "program m;\n  logic v;\n  assign v = 1'b1;\nendprogram\n",
        "module m;\n  if (1) begin : g\n    logic v;\n    assign v = 1'b1;\n"
        "  end\nendmodule\n"}) {
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_FALSE(f.diag.HasErrors()) << src;
  }
}

TEST(ContAssignStatementElaboration,
     DISABLED_SelectOfAVariableDeclaredAfterItsContAssignIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  assign v[0] = 1'b1;\n"
      "  logic [1:0] v;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 'v'", 3, "6.5"));
}

TEST(ContAssignStatementElaboration,
     NamesDeclaredAfterTheirConcatenationTargetAreErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  assign {v, w} = 2'b10;\n"
      "  logic v;\n"
      "  wire w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 'v'", 3, "6.5"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 'w'", 4, "6.5"));
}

TEST(ContAssignStatementElaboration,
     VariableDeclaredAfterItsContAssignUnderDefaultNettypeNoneIsReportedOnce) {
  ElabFixture f;
  ElaborateWithPreprocessor(
      "`default_nettype none\n"
      "module m;\n"
      "  assign v = 1'b1;\n"
      "  logic v;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit net 'v' forbidden by `default_nettype none", 3, "22.8"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ContAssignStatementElaboration, NetDeclaredAfterItsContAssignIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  assign n = 1'b1;\n"
      "  wire n;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 'n'", 3, "6.5"));
}

constexpr std::string_view kNettypeTargetDecls =
    "  typedef int TI [3];\n"
    "  nettype TI wTI;\n"
    "  nettype logic [1:0] T2;\n";

constexpr std::string_view kNettypeTargetNets =
    "  wTI a;\n"
    "  wTI m [2];\n"
    "  T2 p [2];\n";

struct NettypeTarget {
  std::string_view assign;
  bool reported;
};

constexpr std::array<NettypeTarget, 6> kNettypeTargets = {{
    {"  assign a = '{1, 2, 3};\n", false},
    {"  assign a[0] = 1;\n", true},
    {"  assign m[1] = '{4, 5, 6};\n", false},
    {"  assign m[1][0] = 4;\n", true},
    {"  assign p[1] = 2'b01;\n", false},
    {"  assign p[1][0] = 1'b0;\n", true},
}};

TEST(ContAssignStatementElaboration,
     NettypeNetArrayElementsAreWholeTargetsWhereverDeclared) {
  for (const NetBodyPlace& place : kNetBodyPlaces) {
    for (const NettypeTarget& target : kNettypeTargets) {
      SCOPED_TRACE(std::format("{}: {}", place.name, target.assign));
      const std::string kBefore =
          std::format("{}{}{}{}", place.head, kNettypeTargetDecls, place.open,
                      kNettypeTargetNets);
      ElabFixture f;
      Elaborate(std::format("{}{}{}{}", kBefore, target.assign, place.close,
                            place.tail),
                f);
      if (target.reported) {
        EXPECT_TRUE(ReportedError(
            f.diag.Diagnostics(),
            "a continuous assignment to a net of a user-defined nettype "
            "drives the whole net and cannot index or select into it",
            static_cast<uint32_t>(std::ranges::count(kBefore, '\n') + 1),
            "10.3.2"));
      } else {
        EXPECT_FALSE(f.has_errors);
      }
    }
  }
}

TEST(ContinuousAssignmentToANameOfNothing, DISABLED_ItIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  assign nosuch.w = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "undeclared identifier 'nosuch'", 2, "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InitializedVariableAtAnOutput, AMemberIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module drive(output bit o);
  assign o = 1'b1;
endmodule
module top;
  typedef struct {bit f; bit g;} st;
  st s = '{0, 0};
  drive d(s.f);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 's' has both an initializer and a continuous assignment", 7,
      "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InitializedVariableAtAnOutput, ABitIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module drive(output bit o);
  assign o = 1'b1;
endmodule
module top;
  bit [1:0] v = 0;
  drive d(v[0]);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' has both an initializer and a continuous assignment", 6,
      "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(PropertyBehindAHandle, DISABLED_OneBehindAStaticHandleIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module top;
  class N;
    bit x;
  endclass
  class C;
    static N n = new;
  endclass
  C h = new;
  assign h.n.x = 1'b1;
endmodule
)",
               f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "is a non-static class property, which no continuous or "
                    "procedural continuous assignment may write",
                    9, "6.21"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
