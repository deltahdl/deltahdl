#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_designs_reported.h"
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

std::string ModuleWithAPortOf(std::string_view expression) {
  return "typedef struct packed { logic [3:0] hi; logic lo; } four_t;\n"
         "typedef struct packed { bit [1:0] a; bit b; } two_t;\n"
         "typedef union packed { logic [6:0] a; logic [6:0] b; } union_t;\n"
         "typedef struct { int n; logic [2:0] v; } loose_t;\n"
         "typedef enum logic [2:0] { IDLE, BUSY } enum_t;\n"
         "class box; int v; endclass\n"
         "module m #(parameter logic [4:0] K = 5)\n"
         "    (output .p(" +
         std::string(expression) +
         "));\n"
         "  logic [7:0] arr [2];\n"
         "  logic signed [3:0] sarr [2][3];\n"
         "  byte barr [2];\n"
         "  logic [3:0] x;\n"
         "  logic [5:0] y;\n"
         "  logic signed [6:0] sv;\n"
         "  logic [3:0][4:0] r;\n"
         "  bit [2:0] b;\n"
         "  int i;\n"
         "  real d;\n"
         "  string st;\n"
         "  event ev;\n"
         "  box h;\n"
         "  four_t s;\n"
         "  two_t t;\n"
         "  union_t u;\n"
         "  loose_t l;\n"
         "  enum_t e;\n"
         "  assign w = x[0];\n"
         "  assign v = x[1];\n"
         "endmodule\n";
}

struct ExpressionType {
  std::string_view expression;
  uint32_t width;
  bool is_signed;
  bool is_4state;
  DataTypeKind kind;
};

constexpr ExpressionType kExpressionTypes[] = {
    {"arr[1]", 8, false, true, DataTypeKind::kLogic},
    {"sarr[1][2]", 4, true, true, DataTypeKind::kLogic},
    {"barr[1]", 8, true, false, DataTypeKind::kByte},
    {"s.hi", 4, false, true, DataTypeKind::kLogic},
    {"l.n", 32, true, false, DataTypeKind::kInt},
    {"x + y", 6, false, true, DataTypeKind::kLogic},
    {"K", 5, false, true, DataTypeKind::kLogic},
    {"r[0]", 5, false, true, DataTypeKind::kLogic},
    {"r[1:0]", 10, false, true, DataTypeKind::kLogic},
    {"r[1 +: 2]", 10, false, true, DataTypeKind::kLogic},
    {"r[2][1]", 1, false, true, DataTypeKind::kLogic},
    {"sv", 7, true, true, DataTypeKind::kLogic},
    {"b", 3, false, false, DataTypeKind::kBit},
    {"i", 32, true, false, DataTypeKind::kInt},
    {"s", 5, false, true, DataTypeKind::kLogic},
    {"t", 3, false, false, DataTypeKind::kBit},
    {"u", 7, false, true, DataTypeKind::kLogic},
    {"e", 3, false, true, DataTypeKind::kEnum},
    {"{x, y}", 10, false, true, DataTypeKind::kLogic},
    {"{w, v}", 2, false, true, DataTypeKind::kLogic},
    {"st[0]", 8, true, false, DataTypeKind::kByte},
};

TEST(ExplicitAnsiPortType, APortTakesTheTypeOfItsExpression) {
  for (const ExpressionType& each : kExpressionTypes) {
    SCOPED_TRACE(each.expression);
    ElabFixture f;
    auto* design = ElaborateSrc(ModuleWithAPortOf(each.expression), f, "m");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    const auto& ports = design->top_modules[0]->ports;
    ASSERT_EQ(ports.size(), 1u);
    EXPECT_EQ(ports[0].width, each.width);
    EXPECT_EQ(ports[0].is_signed, each.is_signed);
    EXPECT_EQ(ports[0].is_4state, each.is_4state);
    EXPECT_EQ(ports[0].type_kind, each.kind);
  }
}

struct ExpressionKind {
  std::string_view expression;
  DataTypeKind kind;
};

constexpr ExpressionKind kExpressionKinds[] = {
    {"d", DataTypeKind::kReal},   {"st", DataTypeKind::kString},
    {"ev", DataTypeKind::kEvent}, {"h", DataTypeKind::kNamed},
    {"s", DataTypeKind::kStruct}, {"t", DataTypeKind::kStruct},
    {"u", DataTypeKind::kUnion},  {"l", DataTypeKind::kStruct},
    {"e", DataTypeKind::kEnum},   {"arr[0]", DataTypeKind::kLogic},
};

TEST(ExplicitAnsiPortType, APortKeepsTheKindOfItsExpression) {
  for (const ExpressionKind& each : kExpressionKinds) {
    SCOPED_TRACE(each.expression);
    ElabFixture f;
    auto* design = ElaborateSrc(ModuleWithAPortOf(each.expression), f, "m");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    const auto& ports = design->top_modules[0]->ports;
    ASSERT_EQ(ports.size(), 1u);
    EXPECT_EQ(ports[0].data_kind, each.kind);
  }
}

TEST(ExplicitAnsiPortType, AnExpressionReadsTheOrdinaryPortsBesideIt) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input signed [3:0] a, output .P({a, 1'b1}), output .Q(a),\n"
      "         output .R(a + 8'sd1), input .N());\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 5u);
  EXPECT_EQ(ports[1].width, 5u);
  EXPECT_FALSE(ports[1].is_signed);
  EXPECT_EQ(ports[2].width, 4u);
  EXPECT_TRUE(ports[2].is_signed);
  EXPECT_EQ(ports[3].width, 8u);
  EXPECT_TRUE(ports[3].is_signed);
  EXPECT_EQ(ports[4].name, "N");
  EXPECT_EQ(ports[4].port_expr, nullptr);
}

TEST(AnsiStylePortDeclarations, TheEmptyEscapedNameNamesOneAnsiPort) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input \\ , input \\ );\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "duplicate port name ''", 1,
                            "23.2.2.2"));
  EXPECT_TRUE(
      ElabOk("module m(input \\ , input a);\n"
             "endmodule\n"));
}

TEST(AnsiExplicitInout, AVariableBehindItIsReported) {
  ExpectEachReported(
      "23.3.3.2",
      {
          {R"(module mid(inout .w({a, b}));
  wire a;
  logic b;
endmodule
)",
           "variable data type is not permitted on inout port 'w'", 1},
          {R"(module mid(input var logic x, inout .w(x));
endmodule
)",
           "variable data type is not permitted on inout port 'w'", 1},
          {R"(module mid(inout .w(x));
  logic x;
endmodule
module t;
  wire p;
  mid m(.w(p));
endmodule
)",
           "variable data type is not permitted on inout port 'w'", 1},
      });
}

TEST(AnsiExplicitRef, ANetBehindItIsReported) {
  ExpectEachReported(
      "23.2.2.2",
      {
          {R"(module mid(ref .w(x));
  wire x;
endmodule
module t;
  logic p;
  mid m(.w(p));
endmodule
)",
           "ref port 'w' stands for a net; a ref port is a variable", 1},
      });
}

}  // namespace
