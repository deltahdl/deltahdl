#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "parser/ast_type.h"

namespace {

TEST(AnsiStylePortDeclarations, AnsiPortRedeclaredAsNetIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input logic [7:0] a, output logic y);\n"
      "  wire [7:0] a;\n"
      "  assign y = a[0];\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "redeclaration of ANSI port 'a'", 2, "23.2.2.1"));
}

TEST(AnsiStylePortDeclarations, AnsiPortRedeclaredAsVariableIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input logic [7:0] a, output logic y);\n"
      "  logic [7:0] a;\n"
      "  assign y = a[0];\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "redeclaration of ANSI port 'a'", 2, "23.2.2.1"));
}

TEST(AnsiStylePortDeclarations, DuplicateAnsiPortNameIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input logic a, output logic a);\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "duplicate port name 'a'", 1,
                            "23.2.2.2"));
}

TEST(AnsiStylePortDeclarations, DuplicateExplicitlyNamedAnsiPortIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(output .P1(a), output .P1(b));\n"
      "  logic a, b;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "duplicate port name 'P1'", 1,
                            "23.2.2.2"));
}

TEST(AnsiStylePortDeclarations, AnsiPortsElaborateDirectionAndWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input logic [7:0] a, output logic [3:0] b);\n"
      "  assign b = a[3:0];\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules[0]->ports.size(), 2u);
  EXPECT_EQ(design->top_modules[0]->ports[0].direction, Direction::kInput);
  EXPECT_EQ(design->top_modules[0]->ports[0].width, 8u);
  EXPECT_EQ(design->top_modules[0]->ports[1].direction, Direction::kOutput);
  EXPECT_EQ(design->top_modules[0]->ports[1].width, 4u);
}

TEST(AnsiStylePortDeclarations, ExplicitPortExprSelfDeterminedTypeSetsWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(output .P1(r[3:0]), output .P2({a, b}));\n"
      "  logic [7:0] r;\n"
      "  logic [7:0] a, b;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[0].name, "P1");
  EXPECT_EQ(ports[0].width, 4u);
  EXPECT_EQ(ports[1].name, "P2");
  EXPECT_EQ(ports[1].width, 16u);
}

TEST(AnsiStylePortDeclarations, ExplicitPortExprSimpleIdentifierWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(output .P1(r));\n"
      "  logic [7:0] r;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 1u);
  EXPECT_EQ(ports[0].name, "P1");
  EXPECT_EQ(ports[0].width, 8u);
}

TEST(AnsiStylePortDeclarations, ExplicitPortExprBitSelectIsOneBit) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(output .P1(r[2]));\n"
      "  logic [7:0] r;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 1u);
  EXPECT_EQ(ports[0].width, 1u);
}

TEST(AnsiStylePortDeclarations, ExplicitPortExprIndexedPlusPartSelectWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(output .P1(r[2 +: 3]));\n"
      "  logic [7:0] r;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 1u);
  EXPECT_EQ(ports[0].width, 3u);
}

TEST(AnsiStylePortDeclarations, ExplicitPortExprIndexedMinusPartSelectWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(output .P1(r[5 -: 2]));\n"
      "  logic [7:0] r;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 1u);
  EXPECT_EQ(ports[0].width, 2u);
}

TEST(AnsiStylePortDeclarations, ExplicitPortExprSelfDeterminedSignedness) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(output .P1(rs), output .P2({a, b}));\n"
      "  logic signed [7:0] rs;\n"
      "  logic [7:0] a, b;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[0].name, "P1");
  EXPECT_TRUE(ports[0].is_signed);
  EXPECT_EQ(ports[1].name, "P2");
  EXPECT_FALSE(ports[1].is_signed);
}

TEST(AnsiStylePortDeclarations,
     ADirectionBeforeAPortOfANamedInterfaceIsReported) {
  for (const char* kind : {"module", "interface", "program"}) {
    for (const char* direction : {"input", "output", "inout", "ref"}) {
      SCOPED_TRACE(std::string(kind) + " with " + direction);
      ElabFixture f;
      ElaborateSrc("interface early; logic a; endinterface\n" +
                       std::string(kind) + " m(" + direction + " early p,\n" +
                       direction + " late q);\nend" + kind +
                       "\ninterface late; logic a; endinterface\n",
                   f, "m");
      const auto& diags = f.diag.Diagnostics();
      EXPECT_TRUE(ReportedError(
          diags, "interface port 'p' is declared with a direction", 2,
          "23.2.2.2"));
      EXPECT_TRUE(ReportedError(
          diags, "interface port 'q' is declared with a direction", 3,
          "23.2.2.2"));
      EXPECT_EQ(f.diag.ErrorCount(), 2u);
    }
  }
}

TEST(AnsiStylePortDeclarations,
     ADirectionBeforeANestedInterfacesPortIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  interface inner; logic a; endinterface\n"
      "  module m(input inner p); endmodule\n"
      "  m u();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' is declared with a direction",
                            3, "23.2.2.2"));
}

TEST(AnsiStylePortDeclarations, ANestedInterfacesModportHeadsAnInterfacePort) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  interface inner; logic a; modport mp(input a); endinterface\n"
      "  module m(inner.mp p); endmodule\n"
      "  inner i();\n"
      "  m u(.p(i));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto& children = design->top_modules[0]->children;
  ASSERT_EQ(children.size(), 2u);
  const auto& ports = children[1].resolved->ports;
  ASSERT_EQ(ports.size(), 1u);
  EXPECT_TRUE(ports[0].is_interface_port);
}

TEST(AnsiStylePortDeclarations, ADirectedPortOfATypeNamedLikeAnInterfaceIsOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "typedef logic [6:0] ifc;\n"
      "package p; typedef logic [4:0] other; endpackage\n"
      "module m(input ifc a, output p::other b);\n"
      "endmodule\n"
      "interface ifc; logic a; endinterface\n"
      "interface other; logic a; endinterface\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[0].width, 7u);
  EXPECT_FALSE(ports[0].is_interface_port);
  EXPECT_EQ(ports[1].width, 5u);
  EXPECT_FALSE(ports[1].is_interface_port);
}

TEST(AnsiStylePortDeclarations, AnsiPortBodyDeclDifferentNameIsOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input logic a, output logic y);\n"
      "  logic b;\n"
      "  assign y = a;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
