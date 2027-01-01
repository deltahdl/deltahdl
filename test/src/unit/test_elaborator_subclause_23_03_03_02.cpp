#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>

#include "fixture_elaborator.h"
#include "helpers_designs_reported.h"
#include "helpers_marked_reports.h"
#include "helpers_reported_error.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

TEST(PortConnectionRulesForVariablesElaboration,
     InputPortConnectsToExpression) {
  ElabFixture f;
  EXPECT_TRUE(
      ElabOk("module child(input logic [7:0] a);\n"
             "endmodule\n"
             "module top;\n"
             "  logic [7:0] x;\n"
             "  child u(.a(x + 8'd1));\n"
             "endmodule\n",
             f));
}

TEST(PortConnectionRulesForVariablesElaboration, UnconnectedInputPortNoError) {
  ElabFixture f;
  EXPECT_TRUE(
      ElabOk("module child(input logic [7:0] a);\n"
             "endmodule\n"
             "module top;\n"
             "  child u();\n"
             "endmodule\n",
             f));
}

TEST(PortConnectionRulesForVariablesElaboration,
     InputPortVarWithContAssignErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input var logic a);\n"
      "  assign a = 1'b0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'a' is declared as an input port and "
                            "cannot be the target of an assignment",
                            2, "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     InputPortVarWithProceduralAssignErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input var logic a);\n"
      "  initial a = 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'a' is declared as an input port and "
                            "cannot be the target of an assignment",
                            2, "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     InputPortDrivenFromAlwaysCombIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input var logic a);\n"
      "  always_comb a = 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'a' is declared as an input port and "
                            "cannot be the target of an assignment",
                            2, "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration, OutputPortConnectsToVariable) {
  ElabFixture f;
  EXPECT_TRUE(
      ElabOk("module child(output logic [7:0] y);\n"
             "  assign y = 8'hAB;\n"
             "endmodule\n"
             "module top;\n"
             "  logic [7:0] result;\n"
             "  child u(.y(result));\n"
             "endmodule\n",
             f));
}

TEST(PortConnectionRulesForVariablesElaboration,
     VarOutputPortAndContAssignErrors) {
  ElabFixture f;
  Elaborate(
      "module child(output logic y);\n"
      "endmodule\n"
      "module t;\n"
      "  logic v;\n"
      "  child c(.y(v));\n"
      "  assign v = 1'b0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by both output port and "
                            "continuous assignment",
                            5, "6.5"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     VarOutputPortWithProceduralErrors) {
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
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by output port has "
                            "procedural assignments",
                            5, "6.5"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     VarOutputPortWithInitializerErrors) {
  ElabFixture f;
  Elaborate(
      "module child(output logic y);\n"
      "endmodule\n"
      "module t;\n"
      "  logic v = 1'b0;\n"
      "  child c(.y(v));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by output port has an "
                            "initializer",
                            5, "6.5"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     NetOutputPortAndContAssignAllowed) {
  ElabFixture f;
  auto* design = Elaborate(
      "module child(output logic y);\n"
      "endmodule\n"
      "module t;\n"
      "  wire w;\n"
      "  child c(.y(w));\n"
      "  assign w = 1'b0;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PortConnectionRulesForVariablesElaboration,
     OutputPortConcatVariableElementDoubleDriveErrors) {
  ElabFixture f;
  Elaborate(
      "module child(output logic [3:0] y);\n"
      "  assign y = 4'h5;\n"
      "endmodule\n"
      "module t;\n"
      "  logic a, b, c, d;\n"
      "  child u(.y({a, b, c, d}));\n"
      "  assign a = 1'b0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'a' driven by both output port and "
                            "continuous assignment",
                            6, "6.5"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     OutputPortConcatNetElementAllowsExtraDriver) {
  ElabFixture f;
  auto* design = Elaborate(
      "module child(output logic [3:0] y);\n"
      "  assign y = 4'h5;\n"
      "endmodule\n"
      "module t;\n"
      "  wire w0, w1, w2, w3;\n"
      "  child u(.y({w0, w1, w2, w3}));\n"
      "  assign w0 = 1'b0;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PortConnectionRulesForVariablesElaboration,
     OutputPortConcatVariableDrivenByTwoOutputsErrors) {
  ElabFixture f;
  Elaborate(
      "module child(output logic [1:0] y);\n"
      "  assign y = 2'b0;\n"
      "endmodule\n"
      "module t;\n"
      "  logic a, b;\n"
      "  child u1(.y({a, b}));\n"
      "  child u2(.y({b, a}));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'a' driven by multiple outputs", 7,
                            "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     OutputPortConnectsToVariableConcatenation) {
  ElabFixture f;
  auto* design = Elaborate(
      "module child(output logic [3:0] y);\n"
      "  assign y = 4'h5;\n"
      "endmodule\n"
      "module t;\n"
      "  logic a, b, c, d;\n"
      "  child u(.y({a, b, c, d}));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(PortConnectionRulesForVariablesElaboration,
     AVariableOnEitherSideOfAnInoutPortIsReportedForItsSide) {
  ElabFixture f;
  ElaborateSrc(
      "module child(inout var logic a);\n"
      "endmodule\n"
      "module top;\n"
      "  logic v;\n"
      "  child u(.a(v));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable data type is not permitted on inout "
                            "port 'a'",
                            1, "23.3.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' cannot be connected to inout port "
                            "'a'",
                            5, "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     InoutPortWithVarKeywordErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(inout var logic [7:0] a);\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable data type is not permitted on inout "
                            "port 'a'",
                            1, "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     VariableConnectedToInoutPortErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(inout logic w);\n"
      "endmodule\n"
      "module top;\n"
      "  logic v;\n"
      "  child u(.w(v));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' cannot be connected to inout "
                            "port 'w'",
                            5, "23.3.3.3"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     RefPortBindingHasRefDirection) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(ref logic [7:0] v);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] x;\n"
      "  child u(.v(x));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1u);
  const auto& bindings = mod->children[0].port_bindings;
  ASSERT_EQ(bindings.size(), 1u);
  EXPECT_EQ(bindings[0].direction, Direction::kRef);
}

TEST(PortConnectionRulesForVariablesElaboration, RefPortConnectedToNetErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(ref logic [7:0] v);\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] w;\n"
      "  child u(.v(w));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net 'w' cannot be connected to ref port 'v'", 5,
                            "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration, RefPortLeftUnconnectedErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(ref logic [7:0] v);\n"
      "endmodule\n"
      "module top;\n"
      "  child u();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref port 'v' of module 'child' cannot be left "
                            "unconnected",
                            4, "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     RefPortConnectedToNonEquivalentVariableErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(ref logic [7:0] v);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [3:0] x;\n"
      "  child u(.v(x));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "ref port 'v' requires an equivalent variable data type", 5, "23.3.3.2"));
}

std::string RefPortOnAPortOf(const std::string& parent_port) {
  return "module leaf(ref logic [7:0] p);\n"
         "endmodule\n"
         "module mid(" +
         parent_port +
         ");\n"
         "  leaf u(.p(a));\n"
         "endmodule\n";
}

TEST(PortConnectionRulesForVariablesElaboration,
     ARefPortOnAPortOfTheParentOfAnotherWidthErrors) {
  for (const char* direction : {"ref", "input var", "output var"}) {
    SCOPED_TRACE(direction);
    ElabFixture f;
    ElaborateSrc(RefPortOnAPortOf(std::string(direction) + " logic a"), f);
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "ref port 'p' requires an equivalent variable data type",
                      4, "23.3.3.2"));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
  }
}

TEST(PortConnectionRulesForVariablesElaboration,
     ARefPortOnAPortOfTheParentOfItsTypeIsAccepted) {
  for (const char* direction : {"ref", "input var", "output var"}) {
    ElabFixture f;
    ElaborateSrc(RefPortOnAPortOf(std::string(direction) + " logic [7:0] a"),
                 f);
    EXPECT_FALSE(f.diag.HasErrors()) << direction;
  }
}

TEST(PortConnectionRulesForVariablesElaboration,
     ARefPortOnANetPortOfTheParentErrorsOnce) {
  ElabFixture f;
  ElaborateSrc(RefPortOnAPortOf("input wire logic a"), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net 'a' cannot be connected to ref port 'p'", 4,
                            "23.3.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(PortConnectionRulesForVariablesElaboration,
     PortVariableToInterconnectNetErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(output logic y);\n"
      "  assign y = 1'b0;\n"
      "endmodule\n"
      "module top;\n"
      "  interconnect ic;\n"
      "  child u(.y(ic));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port variable 'y' cannot be connected to "
                            "interconnect 'ic'",
                            6, "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     PortVariableToInterconnectPortErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input var logic a);\n"
      "endmodule\n"
      "module mid(interconnect ic);\n"
      "  child u(.a(ic));\n"
      "endmodule\n"
      "module top;\n"
      "  interconnect w;\n"
      "  mid m(.ic(w));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port variable 'a' cannot be connected to "
                            "interconnect 'ic'",
                            4, "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     RefConnectionMayBeInitializedAndAssignedProcedurally) {
  ElabFixture f;
  EXPECT_TRUE(
      ElabOk("module child(ref int r);\n"
             "  initial #1 r = 1;\n"
             "endmodule\n"
             "module top;\n"
             "  int v = 10;\n"
             "  child c(.r(v));\n"
             "  initial #2 v = 20;\n"
             "endmodule\n",
             f));
}

constexpr const char* kDrivenLeaf =
    "module leaf(output logic y);\n"
    "  assign y = 1'b1;\n"
    "endmodule\n";

struct PortedVariables {
  const char* written;
  const char* body;
};

constexpr PortedVariables kSeparateVariables[] = {
    {"each iteration of a loop generate block",
     "  for (genvar i = 0; i < 2; i++) begin : g\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "  end\n"},
    {"a concatenation in each iteration of a loop generate block",
     "  for (genvar i = 0; i < 2; i++) begin : g\n"
     "    logic v;\n"
     "    leaf u(.y({v}));\n"
     "  end\n"},
    {"an if-generate block and a case-generate block",
     "  if (1) begin : a\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "  end\n"
     "  case (1)\n"
     "    1: begin : b\n"
     "      logic v;\n"
     "      leaf u(.y(v));\n"
     "    end\n"
     "  endcase\n"},
    {"a block and one within it",
     "  if (1) begin : a\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "    if (1) begin : b\n"
     "      logic v;\n"
     "      leaf w(.y(v));\n"
     "    end\n"
     "  end\n"},
    {"the module and a block",
     "  logic v;\n"
     "  leaf m(.y(v));\n"
     "  if (1) begin : g\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "  end\n"},
    {"a module's variable of a continuous assignment and a block's on a port",
     "  logic v;\n"
     "  assign v = 1'b0;\n"
     "  if (1) begin : g\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "  end\n"},
    {"a module's variable of an initializer and a block's on a port",
     "  logic v = 1'b0;\n"
     "  if (1) begin : g\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "  end\n"},
    {"a module's variable of a procedure and a block's on a port",
     "  logic v;\n"
     "  initial v = 1'b0;\n"
     "  if (1) begin : g\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "  end\n"},
    {"a module's variable on a port and a block's otherwise written ones",
     "  logic v;\n"
     "  leaf m(.y(v));\n"
     "  if (1) begin : a\n"
     "    logic v;\n"
     "    assign v = 1'b0;\n"
     "  end\n"
     "  if (1) begin : b\n"
     "    logic v = 1'b0;\n"
     "  end\n"
     "  if (1) begin : c\n"
     "    logic v;\n"
     "    initial v = 1'b0;\n"
     "  end\n"},
};

TEST(PortConnectionRulesForVariablesElaboration,
     VariablesOfOneNameInSeparateScopesAreSeparate) {
  for (const PortedVariables& form : kSeparateVariables) {
    ElabFixture f;
    EXPECT_TRUE(ElabOk(
        std::string(kDrivenLeaf) + "module t;\n" + form.body + "endmodule\n",
        f))
        << form.written;
  }
}

TEST(PortConnectionRulesForVariablesElaboration,
     VariablesOfOneNameInTheBlocksOfTwoModulesAreSeparate) {
  ElabFixture f;
  const std::string kBlock =
      "  if (1) begin : g\n"
      "    logic v;\n"
      "    leaf u(.y(v));\n"
      "  end\n"
      "endmodule\n";
  EXPECT_TRUE(ElabOk(std::string(kDrivenLeaf) + "module a;\n" + kBlock +
                         "module b;\n" + kBlock +
                         "module t;\n"
                         "  a a0();\n"
                         "  a a1();\n"
                         "  b b0();\n"
                         "endmodule\n",
                     f));
}

struct PortedTwice {
  const char* body;
  const char* message;
  uint32_t line;
  const char* subclause;
};

constexpr const char* kTwoOutputs = "variable 'v' driven by multiple outputs";
constexpr const char* kAssignedToo =
    "variable 'v' driven by both output port and continuous assignment";
constexpr const char* kInitializedToo =
    "variable 'v' driven by output port has an initializer";
constexpr const char* kWrittenToo =
    "variable 'v' driven by output port has procedural assignments";

constexpr PortedTwice kOneVariable[] = {
    {"  if (1) begin : g\n"
     "    logic v;\n"
     "    leaf a(.y(v));\n"
     "    leaf b(.y(v));\n"
     "  end\n",
     kTwoOutputs, 8, "23.3.3.2"},
    {"  logic v;\n"
     "  leaf m(.y(v));\n"
     "  if (1) begin : g\n"
     "    leaf u(.y(v));\n"
     "  end\n",
     kTwoOutputs, 8, "23.3.3.2"},
    {"  logic v;\n"
     "  for (genvar i = 0; i < 2; i++) begin : g\n"
     "    leaf u(.y(v));\n"
     "  end\n",
     kTwoOutputs, 7, "23.3.3.2"},
    {"  if (1) begin : a\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "    if (1) begin : b\n"
     "      leaf w(.y(v));\n"
     "    end\n"
     "  end\n",
     kTwoOutputs, 9, "23.3.3.2"},
    {"  if (1) begin : g\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "    assign v = 1'b0;\n"
     "  end\n",
     kAssignedToo, 7, "6.5"},
    {"  if (1) begin : g\n"
     "    logic v;\n"
     "    assign v = 1'b0;\n"
     "    leaf u(.y(v));\n"
     "  end\n",
     kAssignedToo, 8, "6.5"},
    {"  logic v;\n"
     "  assign v = 1'b0;\n"
     "  if (1) begin : g\n"
     "    leaf u(.y(v));\n"
     "  end\n",
     kAssignedToo, 8, "6.5"},
    {"  if (1) begin : g\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "    and n(v, 1'b1, 1'b1);\n"
     "  end\n",
     kAssignedToo, 7, "6.5"},
    {"  if (1) begin : g\n"
     "    logic v = 1'b0;\n"
     "    leaf u(.y(v));\n"
     "  end\n",
     kInitializedToo, 7, "6.5"},
    {"  if (1) begin : g\n"
     "    logic v;\n"
     "    leaf u(.y(v));\n"
     "    initial v = 1'b0;\n"
     "  end\n",
     kWrittenToo, 7, "6.5"},
    {"  if (1) begin : g\n"
     "    logic v;\n"
     "    initial v = 1'b0;\n"
     "    leaf u(.y(v));\n"
     "  end\n",
     kWrittenToo, 8, "6.5"},
    {"  logic v;\n"
     "  initial v = 1'b0;\n"
     "  if (1) begin : g\n"
     "    leaf u(.y(v));\n"
     "  end\n",
     kWrittenToo, 8, "6.5"},
};

TEST(PortConnectionRulesForVariablesElaboration,
     AVariableABlockPutsOnAPortHasNoOtherWriter) {
  for (const PortedTwice& form : kOneVariable) {
    ElabFixture f;
    ElaborateSrc(
        std::string(kDrivenLeaf) + "module t;\n" + form.body + "endmodule\n",
        f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), form.message, form.line,
                              form.subclause))
        << form.body;
  }
}

TEST(PortConnectionRulesForVariablesElaboration,
     AnImplicitConnectionInABlockDrivesTheNearestVariable) {
  for (const char* connection : {".y(y)", ".y", ".*"}) {
    const std::string kHead = std::format(
        "{}module t;\n"
        "  logic y;\n"
        "  leaf m({});\n",
        kDrivenLeaf, connection);
    ElabFixture own;
    EXPECT_TRUE(
        ElabOk(std::format("{}  for (genvar i = 0; i < 2; i++) begin : g\n"
                           "    logic y;\n"
                           "    leaf u({});\n"
                           "  end\n"
                           "endmodule\n",
                           kHead, connection),
               own))
        << connection;
    ElabFixture shared;
    ElaborateSrc(std::format("{}  if (1) begin : g\n"
                             "    leaf u({});\n"
                             "  end\n"
                             "endmodule\n",
                             kHead, connection),
                 shared);
    EXPECT_TRUE(ReportedError(shared.diag.Diagnostics(),
                              "variable 'y' driven by multiple outputs", 8,
                              "23.3.3.2"))
        << connection;
    ElabFixture twice;
    ElaborateSrc(std::format("{0}  if (1) begin : g\n"
                             "    logic y;\n"
                             "    leaf u({1});\n"
                             "    leaf w({1});\n"
                             "  end\n"
                             "endmodule\n",
                             kHead, connection),
                 twice);
    EXPECT_TRUE(ReportedError(twice.diag.Diagnostics(),
                              "variable 'y' driven by multiple outputs", 10,
                              "23.3.3.2"))
        << connection;
  }
}

TEST(PortConnectionRulesForVariablesElaboration,
     AnImplicitlyConnectedVariableOnlyABlockDeclaresHasNoOtherWriter) {
  struct SecondWriter {
    const char* text;
    const char* message;
    const char* subclause;
  };
  const char* const kAssigned =
      "variable 'y' driven by both output port and continuous assignment";
  const char* const kWritten =
      "variable 'y' driven by output port has procedural assignments";
  const char* const kInitialized =
      "variable 'y' driven by output port has an initializer";
  const std::string kOpen = std::format(
      "{}module t;\n"
      "  if (1) begin : g\n",
      kDrivenLeaf);
  for (const std::string kConnection : {".y", ".*"}) {
    const std::string kLeaf = std::format("leaf u({});", kConnection);
    ElabFixture alone;
    EXPECT_TRUE(ElabOk(std::format("{0}    logic y;\n"
                                   "    {1}\n"
                                   "  end\n"
                                   "  if (1) begin : h\n"
                                   "    logic y;\n"
                                   "    {1}\n"
                                   "  end\n"
                                   "endmodule\n",
                                   kOpen, kLeaf),
                       alone))
        << kConnection;
    for (const SecondWriter& writer :
         {SecondWriter{.text = "leaf w(@);",
                       .message = "variable 'y' driven by multiple outputs",
                       .subclause = "23.3.3.2"},
          SecondWriter{.text = "assign y = 1'b0;",
                       .message = kAssigned,
                       .subclause = "6.5"},
          SecondWriter{.text = "and n(y, 1'b1, 1'b1);",
                       .message = kAssigned,
                       .subclause = "6.5"},
          SecondWriter{.text = "initial y = 1'b0;",
                       .message = kWritten,
                       .subclause = "6.5"}}) {
      std::string second = writer.text;
      if (const auto kAt = second.find('@'); kAt != std::string::npos)
        second.replace(kAt, 1, kConnection);
      ElabFixture f;
      ElaborateSrc(std::format("{}    logic y;\n"
                               "    {} {}\n"
                               "  end\n"
                               "endmodule\n",
                               kOpen, kLeaf, second),
                   f);
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), writer.message, 7,
                                writer.subclause))
          << kConnection << " " << second;
    }
    ElabFixture initialized;
    ElaborateSrc(std::format("{}    logic y = 1'b0;\n"
                             "    {}\n"
                             "  end\n"
                             "endmodule\n",
                             kOpen, kLeaf),
                 initialized);
    EXPECT_TRUE(
        ReportedError(initialized.diag.Diagnostics(), kInitialized, 7, "6.5"))
        << kConnection;
  }
}

TEST(PortConnectionRulesForVariablesElaboration,
     APortVariableOnAnInterconnectPortAPrimitiveAlsoUsesErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input var logic a);\n"
      "endmodule\n"
      "module mid(interconnect ic);\n"
      "  pullup (ic);\n"
      "  child u(.a(ic));\n"
      "endmodule\n"
      "module top;\n"
      "  interconnect w;\n"
      "  mid m(.ic(w));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "port variable 'a' cannot be connected to interconnect 'ic'", 5,
      "23.3.3.2"));
}

TEST(PortConnectionRulesForVariablesElaboration,
     ARefPortOverAnElementTakesAVariableOfTheElementsType) {
  ExpectMarkedReports(
      {.where = "an array element as the expression of a ref port",
       .src = "module child(ref .Y(arr[1]));\n"
              "  int arr [2];\n"
              "endmodule\n"
              "module top;\n"
              "  int y;\n"
              "  shortint z;\n"
              "  child same(.Y(y));\n"
              "  child narrow(.Y(z));\n"
              "endmodule\n",
       .reported = {"narrow("},
       .accepted = {"same("}},
      "ref port 'Y' requires an equivalent variable data type (port width 32, "
      "connection width 16)",
      "23.3.3.2");
}

TEST(PortConnectionRulesForVariablesElaboration,
     AMemberOfASelectIsConnectedAsItIsWritten) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module sub(input logic x, input logic y, input var int z);\n"
      "endmodule\n"
      "module m;\n"
      "  typedef struct packed {logic f;} t;\n"
      "  t arr[2];\n"
      "  t mat[2][2];\n"
      "  int nums[4];\n"
      "  int i;\n"
      "  sub s(arr[i].f, mat[0][1].f, nums[0:1].sum);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto& bindings = design->top_modules[0]->children[0].port_bindings;
  ASSERT_EQ(bindings.size(), 3u);
  for (const auto& binding : bindings) {
    EXPECT_EQ(binding.connection->kind, ExprKind::kMemberAccess)
        << binding.port_name;
  }
}

struct AssignedInput {
  const char* design;
  const char* name;
  uint32_t line;
};

TEST(VariableBehindAnExplicitPort, AnInputIsNotAssignedInside) {
  const AssignedInput kDesigns[] = {
      {R"(module mid(.w(x));
  input x;
  logic x;
  assign x = 1;
endmodule
)",
       "x", 4},
      {R"(module mid(.w({x, y}));
  input var logic x, y;
  initial y = 1;
endmodule
)",
       "y", 3},
      {R"(module mid(input .w(x));
  logic x;
  assign x = 1;
endmodule
)",
       "x", 3},
  };
  for (const AssignedInput& each : kDesigns) {
    SCOPED_TRACE(each.design);
    ElabFixture f;
    ElaborateSrc(each.design, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              std::string("variable '") + each.name +
                                  "' is declared as an input port and cannot "
                                  "be the target of an assignment",
                              each.line, "23.3.3.2"));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
  }
}

TEST(InoutDeclaredAgain, AsAVariableIsReported) {
  ExpectEachReported(
      "23.3.3.2",
      {
          {R"(module mid(x);
  inout x;
  logic x;
endmodule
)",
           "variable data type is not permitted on inout port 'x'", 3},
          {R"(module mid(.w(x));
  inout x;
  logic x;
endmodule
)",
           "variable data type is not permitted on inout port 'x'", 3},
          {R"(module mid(.w({a, b}));
  inout a, b;
  wire a;
  logic b;
endmodule
)",
           "variable data type is not permitted on inout port 'b'", 4},
      });
}

TEST(VariableOfTheCompilationUnit, TakesOneOutputPort) {
  ExpectEachReported("23.3.3.2",
                     {
                         {R"(logic o;
module m(output wire o);
  assign o = 1;
endmodule
module t;
  m u(.o(o));
  m v(.o(o));
endmodule
)",
                          "variable 'o' driven by multiple outputs", 7},
                     });
}

}  // namespace
