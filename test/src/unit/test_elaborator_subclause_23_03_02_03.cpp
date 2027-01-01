#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/sensitivity.h"
#include "elaborator/type_eval.h"
#include "fixture_elaborator.h"
#include "helpers_port_connection_elab.h"
#include "helpers_reported_error.h"
#include "parser/ast_expr.h"

using namespace delta;

namespace {

TEST(ImplicitNamedPortConnectionElaboration,
     ImplicitConnectionHasCorrectDirection) {
  ElabFixture f;
  ExpectTwoPortDirections(f, ".a, .b");
}

TEST(ImplicitNamedPortConnectionElaboration, ErrorWhenSignalNotDeclared) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a);\n"
      "endmodule\n"
      "module top;\n"
      "  child u0(.a);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "requires signal 'a' to be declared", 4,
                            "23.3.2.3"));
}

TEST(ImplicitNamedPortConnectionElaboration,
     ErrorWhenSignalNotDeclaredEvenWithDefault) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a = 1'b0);\n"
      "endmodule\n"
      "module top;\n"
      "  child u0(.a);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "requires signal 'a' to be declared", 4,
                            "23.3.2.3"));
}

TEST(ImplicitNamedPortConnectionElaboration, NoImplicitNetForUndeclaredSignal) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a);\n"
      "endmodule\n"
      "module top;\n"
      "  child u0(.a);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  for (const auto& net : mod->nets) {
    EXPECT_NE(net.name, "a");
  }
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "implicit named port connection '.a' requires signal 'a' "
                    "to be declared in the instantiating scope",
                    4, "23.3.2.3"));
}

TEST(ImplicitNamedPortConnectionElaboration, MixedImplicitAndExplicitResolve) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a, input logic b, output logic c);\n"
      "  assign c = a & b;\n"
      "endmodule\n"
      "module top;\n"
      "  logic a, x, c;\n"
      "  child u0(.a, .b(x), .c);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1u);
  const auto& bindings = mod->children[0].port_bindings;
  ASSERT_EQ(bindings.size(), 3u);
  EXPECT_NE(bindings[0].connection, nullptr);
  EXPECT_NE(bindings[1].connection, nullptr);
  EXPECT_NE(bindings[2].connection, nullptr);
}

TEST(ImplicitNamedPortConnectionElaboration, ErrorForNonEquivalentDataTypes) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic [7:0] a);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [3:0] a;\n"
      "  child u0(.a);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "requires equivalent data types", 5, "23.3.2.3"));
}

TEST(ImplicitNamedPortConnectionElaboration,
     ImplicitConnectionDoesNotUseDefault) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a = 1'b1);\n"
      "endmodule\n"
      "module top;\n"
      "  logic a;\n"
      "  child u0(.a);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1u);
  const auto& bindings = mod->children[0].port_bindings;
  ASSERT_EQ(bindings.size(), 1u);
  ASSERT_NE(bindings[0].connection, nullptr);
  EXPECT_EQ(bindings[0].connection->kind, ExprKind::kIdentifier);
  EXPECT_EQ(bindings[0].connection->text, "a");
  EXPECT_NE(bindings[0].connection,
            mod->children[0].resolved->ports[0].default_value);
}

TEST(ImplicitNamedPortConnectionElaboration, EmptyParensLeavesPortUnconnected) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a = 1'b1);\n"
      "endmodule\n"
      "module top;\n"
      "  logic a;\n"
      "  child u0(.a());\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1u);
  const auto& bindings = mod->children[0].port_bindings;
  ASSERT_EQ(bindings.size(), 1u);
  ASSERT_NE(bindings[0].connection, nullptr);
  EXPECT_EQ(bindings[0].connection->kind, ExprKind::kUnbasedUnsizedLiteral);
  EXPECT_NE(mod->children[0].resolved->ports[0].default_value, nullptr);
}

TEST(ImplicitNamedPortConnectionElaboration, ErrorForDissimilarNetTypes) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(inout wand a);\n"
      "endmodule\n"
      "module top;\n"
      "  wor a;\n"
      "  child u0(.a);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "between dissimilar net types", 5, "23.3.2.3"));
}

TEST(ImplicitNamedPortConnectionElaboration,
     ExplicitDissimilarNetTypesOnlyWarns) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(inout wand a);\n"
      "endmodule\n"
      "module top;\n"
      "  wor a;\n"
      "  child u0(.a(a));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_GT(WarningCount(f.diag), 0u);
}

TEST(ImplicitNamedPortConnectionElaboration,
     EquivalentNetTypesConnectWithoutError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(inout wire a);\n"
      "endmodule\n"
      "module top;\n"
      "  tri a;\n"
      "  child u0(.a);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1u);
  const auto& bindings = mod->children[0].port_bindings;
  ASSERT_EQ(bindings.size(), 1u);
  EXPECT_NE(bindings[0].connection, nullptr);
}

TEST(ImplicitNamedPortConnectionElaboration,
     ErrorWhenInterfaceInstanceNotDeclared) {
  ElabFixture f;
  ElaborateSrc(
      "interface test_bus;\n"
      "  logic test_pad;\n"
      "endinterface\n"
      "module sub(test_bus iface);\n"
      "endmodule\n"
      "module top;\n"
      "  sub sub (.iface);\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "requires signal 'iface' to be declared", 7,
                            "23.3.2.3"));
}

TEST(ImplicitNamedPortConnectionElaboration,
     SameWidthButNonEquivalentTypesAreReported) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input var int a, input var logic signed [7:0] b,\n"
      "             input logic [7:0] c, input var bit [3:0] d,\n"
      "             output logic [7:0] e);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [31:0] a;\n"
      "  logic [7:0] b, c;\n"
      "  bit [3:0] d;\n"
      "  wire [7:0] e;\n"
      "  child u0(.a, .b, .c, .d, .e);\n"
      "endmodule\n",
      f);
  const char* message = "differ in signing or in their number of states";
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "'.a' requires equivalent",
                            10, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "'.b' requires equivalent",
                            10, "23.3.2.3"));
  for (const char* port : {"'.c'", "'.d'", "'.e'"}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), port, 10, "23.3.2.3"))
        << port;
  }
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 10, "23.3.2.3"));
}

TEST(ImplicitNamedPortConnectionElaboration, ImportedNamesAreDeclared) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  logic a, b;\n"
      "endpackage\n"
      "package q;\n"
      "  logic c;\n"
      "endpackage\n"
      "package r;\n"
      "  logic e;\n"
      "endpackage\n"
      "module child(input logic a, input logic b, input logic c,\n"
      "             input logic e);\n"
      "endmodule\n"
      "module top;\n"
      "  import p::a;\n"
      "  import q::*;\n"
      "  import p::*;\n"
      "  if (1) begin : g\n"
      "    import r::e;\n"
      "  end\n"
      "  child u0(.a, .b, .c, .e);\n"
      "endmodule\n",
      f);
  for (const char* name : {"'a'", "'b'", "'c'"}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                               std::string("requires signal ") + name, 20,
                               "23.3.2.3"))
        << name;
  }
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "requires signal 'e'", 20,
                            "23.3.2.3"));
}

TEST(ImplicitNamedConnectionRules, ASignalDeclaredAfterTheConnectionIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "module c(input a);\nendmodule\nmodule t;\n  c u(.a);\n  wire a;\n"
      "endmodule\n",
      f, "t");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "implicit named port connection '.a' requires "
                            "signal 'a' to be declared in the instantiating "
                            "scope",
                            4, "23.3.2.3"));
}

TEST(ImplicitNamedConnectionRules, ADissimilarPairThatDoesNotWarnIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module c(inout wand w);\nendmodule\nmodule t;\n  wire w;\n"
      "  c u(.w);\nendmodule\n",
      f, "t");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(ImplicitNamedConnectionRules,
     ADissimilarPairThatWarnsExplicitlyIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "module c(inout wand w);\nendmodule\nmodule t;\n  wor w;\n"
      "  c u(.w);\nendmodule\n",
      f, "t");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.w' between dissimilar net types", 5,
      "23.3.2.3"));
}

TEST(ImplicitNamedPortConnectionElaboration,
     AnInterconnectPortAndAVariableOnANetPortAreAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(inout interconnect a, input wire b);\n"
             "endmodule\n"
             "module top;\n"
             "  wire a;\n"
             "  logic b;\n"
             "  child u(.a, .b);\n"
             "endmodule\n"));
}

TEST(ImplicitNamedPortConnectionElaboration,
     StatesOfAStructureUnionOrEnumerationPortComeFromItsWholeType) {
  ExpectPortStatesJudgedByTheWholeType(".s, .so, .u, .e, .lo, .hi", "23.3.2.3");
}

TEST(ImplicitNamedPortConnectionElaboration,
     APortOverAnElementIsJudgedByTheElementsType) {
  ExpectElementPortJudgedByItsType("named", ".x", "23.3.2.3");
}

struct BlockConnection {
  std::string body;
  std::string message;
  uint32_t line;
};

const char* const kPortsNamedY =
    "package r;\n  typedef logic [7:0] y;\nendpackage\n"
    "package q;\n  parameter logic [7:0] y = 5;\nendpackage\n"
    "module sink(input logic [7:0] y);\nendmodule\n"
    "module leaf(output logic [7:0] y);\nendmodule\n"
    "module count(input integer y);\nendmodule\n"
    "module c(inout wand w);\nendmodule\n";

void ExpectBlockConnections(const std::vector<BlockConnection>& forms,
                            std::string_view connection,
                            std::string_view subclause) {
  for (const BlockConnection& form : forms) {
    std::string body = form.body;
    body.replace(body.find("(@)"), 3, std::format("({})", connection));
    ElabFixture f;
    ElaborateSrc(kPortsNamedY + ("module t;\n" + body) + "endmodule\n", f);
    if (form.message.empty()) {
      EXPECT_TRUE(f.diag.Diagnostics().empty()) << connection << body;
    } else {
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), form.message, form.line,
                                subclause))
          << connection << body;
    }
  }
}

TEST(ImplicitConnectionInAGenerateBlock, IsJudgedByTheNearestDeclaration) {
  const std::string kOfModule = "  logic [7:0] y;\n";
  const std::string kOpen = "  if (1) begin : g\n";
  const std::string kConnect = "    sink s(@);\n  end\n";
  const std::string kWidths =
      "requires equivalent data types (port width 8, signal width 4)";
  const std::string kSigning = "differ in signing or in their number of states";
  const std::vector<BlockConnection> kForms = {
      {kOfModule + kOpen + "    logic [3:0] y;\n" + kConnect, kWidths, 19},
      {kOpen + "    logic [3:0] y;\n" + kConnect, kWidths, 18},
      {kOpen + "    wire [3:0] y;\n" + kConnect, kWidths, 18},
      {kOfModule + kOpen + "    bit [7:0] y;\n" + kConnect, kSigning, 19},
      {kOfModule + kOpen + "    logic signed [7:0] y;\n" + kConnect, kSigning,
       19},
      {kOfModule + kOpen + "    logic [7:0] y;\n" + kConnect, "", 0},
      {"  logic [3:0] y;\n" + kOpen + "    logic [7:0] y;\n" + kConnect, "", 0},
      {kOpen + "    logic [7:0] y;\n    if (1) begin : h\n      sink s(@);\n"
               "    end\n  end\n",
       "", 0},
      {kOfModule + kOpen + "    typedef logic [3:0] x;\n" + kConnect, "", 0},
  };
  ExpectBlockConnections(kForms, ".y", "23.3.2.3");
  ExpectBlockConnections(kForms, ".*", "23.3.2.4");
}

TEST(ImplicitConnectionInAGenerateBlock, IsJudgedByTheNearestNetsType) {
  const std::vector<BlockConnection> kForms = {
      {"  wire w;\n  if (1) begin : g\n    wor w;\n    c u(@);\n  end\n",
       "between dissimilar net types", 19},
      {"  wor w;\n  if (1) begin : g\n    wand w;\n    c u(@);\n  end\n", "",
       0},
  };
  ExpectBlockConnections(kForms, ".w", "23.3.2.3");
  ExpectBlockConnections(kForms, ".*", "23.3.2.4");
}

TEST(ImplicitConnectionInAGenerateBlock, ANameNoVisibleScopeDeclaresIsAnError) {
  const std::string kMessage = "requires signal 'y' to be declared";
  ExpectBlockConnections(
      {{"  if (1) begin : g\n    sink s(@);\n    logic [7:0] y;\n  end\n",
        kMessage, 17},
       {"  if (1) begin : g\n    logic [7:0] y;\n  end\n"
        "  if (1) begin : h\n    sink s(@);\n  end\n",
        kMessage, 20},
       {"  logic [7:0] y;\n  if (1) begin : g\n    typedef logic [7:0] y;\n"
        "    sink s(@);\n  end\n",
        kMessage, 19},
       {"  logic [7:0] y;\n  if (1) begin : g\n    typedef logic [7:0] y;\n"
        "    if (1) begin : h\n      sink s(@);\n    end\n  end\n",
        kMessage, 20},
       {"  logic [7:0] y;\n  if (1) begin : g\n    import r::y;\n"
        "    sink s(@);\n  end\n",
        kMessage, 19},
       {"  localparam type y = logic [7:0];\n  sink s(@);\n", kMessage, 17}},
      ".y", "23.3.2.3");
}

TEST(ImplicitConnectionToAConstant, IsJudgedByTheConstantsType) {
  const std::string kSigning = "differ in signing or in their number of states";
  const std::vector<BlockConnection> kForms = {
      {"  localparam logic [3:0] y = 5;\n  sink s(@);\n",
       "requires equivalent data types (port width 8, signal width 4)", 17},
      {"  localparam bit [7:0] y = 5;\n  sink s(@);\n", kSigning, 17},
      {"  localparam y = 8'sh05;\n  sink s(@);\n", kSigning, 17},
      {"  localparam logic [7:0] y = 5;\n  sink s(@);\n", "", 0},
      {"  localparam logic [3:0] x = 5;\n  localparam logic [7:0] y = 5;\n"
       "  sink s(@);\n",
       "", 0},
      {"  localparam logic [7:0] y = 5;\n  localparam logic [3:0] x = 5;\n"
       "  sink s(@);\n",
       "", 0},
      {"  localparam y = 8'h05;\n  sink s(@);\n", "", 0},
      {"  localparam y = 1.5;\n  sink s(@);\n",
       "requires equivalent data types (port width 8, signal width 64)", 17},
      {"  localparam string y = \"a\";\n  sink s(@);\n", kSigning, 17},
      {"  for (genvar y = 0; y < 2; y++) begin : g\n    sink s(@);\n  end\n",
       "requires equivalent data types (port width 8, signal width 32)", 17},
      {"  for (genvar y = 0; y < 2; y++) begin : g\n    count s(@);\n  end\n",
       "", 0},
  };
  ExpectBlockConnections(kForms, ".y", "23.3.2.3");
  ExpectBlockConnections(kForms, ".*", "23.3.2.4");
}

TEST(ImplicitConnectionToAConstant, IsNoTargetOfAnOutputPort) {
  const std::string kMessage = "requires signal 'y' to be declared";
  ExpectBlockConnections(
      {{"  localparam logic [7:0] y = 5;\n  leaf u(@);\n", kMessage, 17},
       {"  typedef enum logic [7:0] {y} e_t;\n  leaf u(@);\n", kMessage, 17},
       {"  import q::y;\n  leaf u(@);\n", kMessage, 17}},
      ".y", "23.3.2.3");
}

TEST(ImplicitNamedConnectionRules, ANameThatIsNoPortIsReported) {
  ExpectBlockConnections({{"  logic [7:0] z;\n  sink s(@);\n",
                           "port 'z' not found on module 'sink'", 17}},
                         ".z", "23.3.2.2");
}

TEST(ImplicitNamedConnectionRules, ALabelOfTheUnitIsNoNameOfTheModule) {
  ElabFixture f;
  ElaborateSrc(R"(typedef enum {A, B} e_t;
module k (input var e_t A = B);
endmodule
module t;
  k u (.A);
  initial #1 $display("%0d", u.A);
endmodule
)",
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "requires signal 'A' to be declared", 5,
                            "23.3.2.3"));
}

TEST(ImplicitNamedConnectionRules, AShortrealIsNoMatchForAVectorOfItsSize) {
  ElabFixture f;
  ElaborateSrc(R"(module c(input var shortreal n);
endmodule
module d(input var bit [31:0] r);
endmodule
module t;
  bit [31:0] n = 3;
  shortreal r = 2.5;
  shortreal k = 2.5;
  c u(.*);
  c v(.n);
  d w(.r);
  c ok(.n(k));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.n' requires equivalent data types (one of "
      "the port and the signal is real and the other is not)",
      9, "23.3.2.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.n' requires equivalent data types (one "
      "of the port and the signal is real and the other is not)",
      10, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.r' requires equivalent data types (one "
      "of the port and the signal is real and the other is not)",
      11, "23.3.2.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(ImplicitNamedConnectionRules, ARealIsNoMatchForAVectorOfItsSize) {
  ElabFixture f;
  ElaborateSrc(R"(module c(input var real n);
endmodule
module d(input var bit [63:0] r);
endmodule
module t;
  bit [63:0] n = 3;
  real r = 2.5;
  c u(.n);
  d v(.*);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.n' requires equivalent data types (one "
      "of the port and the signal is real and the other is not)",
      8, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.r' requires equivalent data types (one of "
      "the port and the signal is real and the other is not)",
      9, "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ImplicitConnectionToAConstant, ARealConstantIsNoMatchForAVectorOfItsSize) {
  ElabFixture f;
  ElaborateWithPreprocessor(R"(module c(input var bit [63:0] n);
endmodule
module d(input var real k);
  initial #1 $display("%.1f", k);
endmodule
module t;
  localparam real n = 2.5;
  localparam bit [63:0] k = 3;
  realtime m = 2.5;
  wire w;
  c u(.n);
  d v(.*);
endmodule
module s;
  realtime k = 2.5;
  d v(.k);
  c x(.n(k));
endmodule
)",
                            f, "", true);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.n' requires equivalent data types (one "
      "of the port and the signal is real and the other is not)",
      11, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.k' requires equivalent data types (one of "
      "the port and the signal is real and the other is not)",
      12, "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ImplicitNamedConnectionRules, APortOfTheModuleIsComparedLikeAnySignal) {
  ElabFixture f;
  ElaborateSrc(R"(module narrow(input wire [3:0] n);
endmodule
module whole(input var int n);
endmodule
module plain(input wire logic signed [7:0] n);
endmodule
module mid(input wire [7:0] n);
  plain ok(.n(n));
  wire [7:0] same = n;
  narrow u(.*);
  plain v(.n);
endmodule
module low(input var integer n);
  wire w;
  integer k;
  whole u(.*);
endmodule
module t;
  wire [7:0] a = 3;
  integer b = 3;
  mid m(.n(a));
  low l(.n(b));
endmodule
)",
               f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "implicit .* port connection '.n' requires equivalent data "
                    "types (port width 4, signal width 8)",
                    10, "23.3.2.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      11, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      16, "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(RedeclaredPortConnection,
     ASignalOfOtherStatesThanTheBodyDeclaresIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module c(n);
  input [31:0] n;
  bit [31:0] n;
endmodule
module t;
  logic [31:0] n = 5;
  bit [31:0] k = 5;
  c ok(.n(k));
  c u(.n);
  c v(.*);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      9, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      10, "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(RedeclaredPortConnection, AVectorIsNoMatchForAPortItsBodyDeclaresReal) {
  ElabFixture f;
  ElaborateSrc(R"(module c(r);
  input r;
  real r;
endmodule
module t;
  real r = 1.5;
  logic k = 1;
  if (1) begin : g
    logic r = 1;
    c u(.r);
    c v(.*);
    c w(.r(k));
  end
  c x(.r);
endmodule
)",
               f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "implicit named port connection '.r' requires equivalent "
                    "data types (port width 64, signal width 1)",
                    10, "23.3.2.3"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "implicit .* port connection '.r' requires equivalent data "
                    "types (port width 64, signal width 1)",
                    11, "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

struct OutsideNameConnected {
  const char* design;
  uint32_t named_at;
  uint32_t wildcard_at;
};

TEST(ImplicitConnectionInsideAnExplicitPort, FindsNoSignalOfTheOutsideName) {
  const OutsideNameConnected kDesigns[] = {
      {R"(module inner(inout wand w);
endmodule
module mid(.w(x));
  inout wire x;
  inner u(.w);
  inner v(.*);
endmodule
)",
       5, 6},
      {R"(module inner(input w);
endmodule
module mid(input .w(x));
  wire x;
  inner u(.w);
  inner v(.*);
endmodule
)",
       5, 6},
      {R"(module inner(inout w);
endmodule
module mid(.w(x));
  inout x;
  if (1) begin : g
    inner u(.w);
  end
endmodule
)",
       6, 0},
  };
  for (const OutsideNameConnected& each : kDesigns) {
    SCOPED_TRACE(each.design);
    ElabFixture f;
    ElaborateSrc(each.design, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "implicit named port connection '.w' requires "
                              "signal 'w' to be declared in the instantiating "
                              "scope",
                              each.named_at, "23.3.2.3"));
    EXPECT_EQ(ReportedError(f.diag.Diagnostics(),
                            "implicit .* port connection finds no declaration "
                            "of 'w' in the instantiating scope, and the port "
                            "of module 'inner' has no default value",
                            each.wildcard_at, "23.3.2.4"),
              each.wildcard_at != 0);
    EXPECT_EQ(f.diag.ErrorCount(), each.wildcard_at != 0 ? 2u : 1u);
  }
}

}  // namespace
