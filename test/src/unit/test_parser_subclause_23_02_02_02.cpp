#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "common/diagnostic.h"
#include "fixture_parser.h"
#include "helpers_reported_error.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

TEST(ModuleDeclaration, EmptyPortListParens) {
  auto r = Parse("module m(); endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->modules.size(), 1u);
  EXPECT_EQ(r.cu->modules[0]->name, "m");
}

TEST(PortDeclParsing, InoutWirePackedDims) {
  auto r = Parse("module m(inout wire [7:0] bus); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInout);
  EXPECT_EQ(port.name, "bus");
  EXPECT_NE(port.data_type.packed_dim_left, nullptr);
}

TEST(PortDeclParsing, InoutTriNetType) {
  auto r = Parse("module m(inout tri [3:0] d); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInout);
  EXPECT_EQ(port.name, "d");
}

TEST(PortDeclParsing, InputWireNetType) {
  auto r = Parse("module m(input wire [7:0] d); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_EQ(port.name, "d");
  EXPECT_NE(port.data_type.packed_dim_left, nullptr);
}

TEST(PortDeclParsing, InputVariablePortTypeLogic) {
  auto r = Parse("module m(input logic [15:0] data); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
}

TEST(PortDeclParsing, InputVariablePortTypeVar) {
  auto r = Parse("module m(input var logic [7:0] d); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_EQ(port.name, "d");
}

TEST(PortDeclParsing, InputIntegerAtomType) {
  auto r = Parse("module m(input int idx); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kInt);
}

TEST(PortDeclParsing, OutputRegNetType) {
  auto r = Parse("module m(output reg [3:0] q); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kOutput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kReg);
}

TEST(PortDeclParsing, OutputVariablePortTypeLogic) {
  auto r = Parse("module m(output logic [7:0] result); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kOutput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
  EXPECT_EQ(port.name, "result");
}

TEST(PortDeclParsing, OutputVariablePortTypeVar) {
  auto r = Parse("module m(output var logic q); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kOutput);
  EXPECT_EQ(port.name, "q");
}

TEST(PortDeclParsing, RefLogicPort) {
  auto r = Parse("module m(ref logic [7:0] d); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kRef);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
  EXPECT_EQ(port.name, "d");
}

TEST(PortDeclParsing, RefIntPort) {
  auto r = Parse("module m(ref int arr); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kRef);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kInt);
}

TEST(PortDeclParsing, RefWithUnpackedDims) {
  auto r = Parse("module m(ref int arr [4]); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kRef);
  EXPECT_FALSE(port.unpacked_dims.empty());
}

TEST(PortDeclParsing, AllFourDirections) {
  auto r = Parse(
      "module m(input logic a, output logic b,\n"
      "         inout wire c, ref logic d);\n"
      "endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->modules[0]->ports.size(), 4u);
  EXPECT_EQ(r.cu->modules[0]->ports[0].direction, Direction::kInput);
  EXPECT_EQ(r.cu->modules[0]->ports[1].direction, Direction::kOutput);
  EXPECT_EQ(r.cu->modules[0]->ports[2].direction, Direction::kInout);
  EXPECT_EQ(r.cu->modules[0]->ports[3].direction, Direction::kRef);
}

TEST(PortDeclParsing, OutputByteType) {
  auto r = Parse("module m(output byte b); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kOutput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kByte);
}

TEST(PortDeclParsing, InputLongintType) {
  auto r = Parse("module m(input longint addr); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLongint);
}

TEST(PortDeclParsing, OutputShortintType) {
  auto r = Parse("module m(output shortint val); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kOutput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kShortint);
}

TEST(PortDeclParsing, InputWithUnpackedDims) {
  auto r = Parse("module m(input logic a [3:0]); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_FALSE(port.unpacked_dims.empty());
}

TEST(PortDeclParsing, ExplicitlyNamedPortWithExpression) {
  auto r = Parse("module m(output .P1(r[3:0])); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kOutput);
  EXPECT_EQ(port.name, "P1");
  EXPECT_NE(port.port_expr, nullptr);
}

TEST(PortDeclParsing, ExplicitlyNamedPortEmptyExpression) {
  auto r = Parse("module m(output .P1()); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kOutput);
  EXPECT_EQ(port.name, "P1");
  EXPECT_EQ(port.port_expr, nullptr);
}

TEST(PortDeclParsing, ExplicitlyNamedPortNoDirection) {
  auto r = Parse("module m(.P1(x)); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kNone);
  EXPECT_EQ(port.name, "P1");
  EXPECT_NE(port.port_expr, nullptr);
}

TEST(PortDeclParsing, MultipleExplicitlyNamedPorts) {
  auto r = Parse(
      "module mymod (\n"
      "  output .P1(r[3:0]),\n"
      "  output .P2(r[7:4]),\n"
      "  ref    .Y(x),\n"
      "  input  R);\n"
      "endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->modules[0]->ports.size(), 4u);
  EXPECT_EQ(r.cu->modules[0]->ports[0].name, "P1");
  EXPECT_NE(r.cu->modules[0]->ports[0].port_expr, nullptr);
  EXPECT_EQ(r.cu->modules[0]->ports[1].name, "P2");
  EXPECT_NE(r.cu->modules[0]->ports[1].port_expr, nullptr);
  EXPECT_EQ(r.cu->modules[0]->ports[2].name, "Y");
  EXPECT_EQ(r.cu->modules[0]->ports[2].direction, Direction::kRef);
  EXPECT_EQ(r.cu->modules[0]->ports[3].name, "R");
  EXPECT_EQ(r.cu->modules[0]->ports[3].direction, Direction::kInput);
}

TEST(PortDeclParsing, LrmExampleAnsiTestModule) {
  auto r = Parse(
      "module test (\n"
      "  input [7:0] a,\n"
      "  input signed [7:0] b, c, d,\n"
      "  output [7:0] e,\n"
      "  output var signed [7:0] f, g,\n"
      "  output signed [7:0] h);\n"
      "endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->modules[0]->ports.size(), 8u);
  EXPECT_EQ(r.cu->modules[0]->ports[0].name, "a");
  EXPECT_EQ(r.cu->modules[0]->ports[0].direction, Direction::kInput);
  EXPECT_EQ(r.cu->modules[0]->ports[7].name, "h");
  EXPECT_EQ(r.cu->modules[0]->ports[7].direction, Direction::kOutput);
}

TEST(PortDeclParsing, InterfacePortWithUnpackedDims) {
  auto r = Parse("module m(interface bus [2]); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_TRUE(port.is_interface_port);
  EXPECT_FALSE(port.unpacked_dims.empty());
}

TEST(PortDeclParsing, ErrorMissingPortName) {
  auto r = Parse("module m(input logic); endmodule");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected identifier, got ')'", 1, "23.2.2.2"));
}

TEST(PortDeclParsing, ErrorMissingCloseParen) {
  auto r = Parse("module m(input logic a; endmodule");
  EXPECT_TRUE(ReportedError(r.diags, "expected ')', got ';'", 1, "23.2.2.2"));
}

TEST(AnsiStylePortDeclarations, MixedAnsiAndNonAnsiHeaderIsError) {
  auto r = Parse("module m(a, input logic b); endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected identifier, got 'input'", 1,
                            "23.2.2.1"));
}

TEST(AnsiStylePortDeclarations, GenericInterfacePortNonAnsiIsError) {
  auto r = Parse(
      "module cpuMod(d, clk);\n"
      "  input interface d;\n"
      "  input logic clk;\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "generic interface port must be declared with "
                            "ANSI-style port declarations",
                            2, "25.3.3"));
}

std::string PortsOf(const std::string& kind, const std::string& ports) {
  return "interface ifc; logic a; modport mp(input a); endinterface\n" + kind +
         " m(" + ports + ");\nend" + kind + "\n";
}

TEST(AnsiStylePortDeclarations, ADirectionBeforeAnInterfacePortIsReported) {
  for (const char* kind : {"module", "interface", "program"}) {
    for (const char* direction : {"input", "output", "inout", "ref"}) {
      for (const char* header : {"interface", "interface.mp", "ifc.mp"}) {
        const std::string kPort = std::string(direction) + " " + header + " p";
        SCOPED_TRACE(std::string(kind) + ": " + kPort);
        auto r = Parse(PortsOf(kind, kPort));
        EXPECT_TRUE(ReportedError(
            r.diags, "interface port 'p' is declared with a direction", 2,
            "23.2.2.2"));
        EXPECT_EQ(r.diags.size(), 1u);
      }
    }
  }
}

TEST(AnsiStylePortDeclarations, AnInterfacePortWithoutADirectionIsAccepted) {
  for (const char* kind : {"module", "interface", "program"}) {
    for (const char* header : {"interface", "interface.mp", "ifc.mp", "ifc"}) {
      const std::string kPort = std::string(header) + " p";
      EXPECT_FALSE(Parse(PortsOf(kind, kPort)).has_errors) << kind << kPort;
      EXPECT_FALSE(Parse(PortsOf(kind, "input logic c, " + kPort)).has_errors)
          << kind << kPort;
    }
  }
}

TEST(AnsiStylePortDeclarations, ExplicitlyNamedAnsiPortConcatenation) {
  auto r = Parse("module m(output .P1({a, b})); endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_TRUE(port.is_explicit_named);
  EXPECT_EQ(port.name, "P1");
  ASSERT_NE(port.port_expr, nullptr);
  EXPECT_EQ(port.port_expr->kind, ExprKind::kConcatenation);
}

TEST(AnsiStylePortDeclarations, ExplicitlyNamedAnsiPortStructMember) {
  auto r = Parse("module m(output .P1(s.m)); endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_TRUE(port.is_explicit_named);
  EXPECT_EQ(port.name, "P1");
  ASSERT_NE(port.port_expr, nullptr);
  EXPECT_EQ(port.port_expr->kind, ExprKind::kMemberAccess);
  EXPECT_FALSE(port.port_expr->is_scope_resolution);
}

TEST(AnsiStylePortDeclarations, ExplicitlyNamedAnsiPortAssignmentPattern) {
  auto r = Parse("module m(output .P1('{a, b})); endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_TRUE(port.is_explicit_named);
  EXPECT_EQ(port.name, "P1");
  ASSERT_NE(port.port_expr, nullptr);
  EXPECT_EQ(port.port_expr->kind, ExprKind::kAssignmentPattern);
}

bool ErrorAtUnder(const std::string& src, uint32_t line,
                  const char* subclause) {
  auto r = Parse(src);
  return r.diags.Any([&](const Diagnostic& d) {
    return d.severity == DiagSeverity::kError && d.loc.line == line &&
           d.subclause == subclause;
  });
}

TEST(OnePortStyle, AnExpressionAfterAnAnsiDeclarationIsRejected) {
  EXPECT_TRUE(
      ErrorAtUnder("module m(input a, {b, c});\nendmodule\n", 1, "23.2.2.2"));
}

TEST(OnePortStyle, DISABLED_ABodyPortDeclarationAfterAnAnsiHeaderIsRejected) {
  EXPECT_TRUE(
      ErrorAtUnder("module m(input a);\ninput b;\nendmodule\n", 2, "23.2.2.2"));
  EXPECT_TRUE(
      ErrorAtUnder("module m();\ninput a;\nendmodule\n", 2, "23.2.2.2"));
}

TEST(OnePortStyle, EachStyleOnItsOwnIsAccepted) {
  EXPECT_FALSE(Parse("module m(input a, input b);\nendmodule\n").has_errors);
  EXPECT_FALSE(
      Parse("module m(a, {b, c});\ninput a, b, c;\nendmodule\n").has_errors);
  EXPECT_FALSE(Parse("module m();\nendmodule\n").has_errors);
}

TEST(AnsiPortRedeclaration,
     DISABLED_ABodyNetOrVariableNamedLikeAPortCitesThisRule) {
  for (const char* item : {"wire [7:0] a;", "logic [7:0] a;"}) {
    auto r =
        Parse(std::string("module m(input logic [7:0] a, output logic y);\n") +
              item + "\nendmodule\n");
    EXPECT_TRUE(
        ReportedError(r.diags, "redeclaration of ANSI port 'a'", 2, "23.2.2.2"))
        << item;
  }
}

TEST(AnsiPortRedeclaration,
     DISABLED_ABodyPortDeclarationOfAnAnsiPortCitesThisRule) {
  EXPECT_TRUE(ErrorAtUnder("module m(input a, b);\ninput a;\nendmodule\n", 2,
                           "23.2.2.2"));
}

TEST(AnsiPortRedeclaration, ABodyDeclarationOfAnotherNameIsAccepted) {
  auto r = Parse(
      "module m(input logic [7:0] a, output logic y);\n"
      "wire [7:0] c;\nlogic [7:0] d;\nendmodule\n");
  EXPECT_FALSE(r.has_errors);
}

}  // namespace
