#include <gtest/gtest.h>

#include <cstddef>
#include <format>

#include "fixture_parser.h"
#include "helpers_reported_error.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

TEST(PortDeclParsing, FirstPortAllOmittedIsNonAnsi) {
  auto r = Parse(
      "module m(x, y);\n"
      "  input x;\n"
      "  output y;\n"
      "endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(r.cu->modules[0]->is_non_ansi_ports);
}

TEST(PortDeclParsing, FirstPortWithTypeKeywordIsAnsi) {
  auto r = Parse("module m(wire x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_FALSE(r.cu->modules[0]->is_non_ansi_ports);
}

TEST(PortDeclParsing, OmittedDirectionWithWireDefaultsToInout) {
  auto r = Parse("module m(wire x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInout);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kWire);
  EXPECT_TRUE(port.data_type.is_net);
  EXPECT_EQ(port.name, "x");
}

TEST(PortDeclParsing, OmittedDirectionWithPackedDimsDefaultsToInout) {
  auto r = Parse("module m([5:0] x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInout);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
  EXPECT_NE(port.data_type.packed_dim_left, nullptr);
}

TEST(PortDeclParsing, InputOmittedTypeDefaultsToLogic) {
  auto r = Parse("module m(input x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
}

TEST(PortDeclParsing, OutputOmittedTypeDefaultsToLogic) {
  auto r = Parse("module m(output x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kOutput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
}

TEST(PortDeclParsing, InoutOmittedTypeDefaultsToLogic) {
  auto r = Parse("module m(inout x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInout);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
}

TEST(PortDeclParsing, RefOmittedTypeDefaultsToLogic) {
  auto r = Parse("module m(ref x [5:0]); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kRef);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
}

TEST(PortDeclParsing, FirstPortExplicitTypeOmittedDirectionDefaultsToInout) {
  auto r = Parse("module m(integer x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_FALSE(r.cu->modules[0]->is_non_ansi_ports);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInout);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kInteger);
  EXPECT_TRUE(port.data_type.is_net);
}

TEST(PortDeclParsing, InputExplicitIntegerKindDefaultsToNet) {
  auto r = Parse("module m(input integer x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kInteger);
  EXPECT_TRUE(port.data_type.is_net);
}

TEST(PortDeclParsing, RefExplicitTypeIsAlwaysVariable) {
  auto r = Parse("module m(ref integer x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kRef);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kInteger);
  EXPECT_FALSE(port.data_type.is_net);
}

TEST(PortDeclParsing, InputKindOmittedDefaultsToNet) {
  auto r = Parse("module m(input x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_TRUE(port.data_type.is_net);
}

TEST(PortDeclParsing, InoutExplicitIntegerKindDefaultsToNet) {
  auto r = Parse("module m(inout integer x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kInteger);
  EXPECT_TRUE(port.data_type.is_net);
}

TEST(PortDeclParsing, OutputImplicitTypeKindDefaultsToNet) {
  auto r = Parse("module m(output x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_TRUE(port.data_type.is_net);
}

TEST(PortDeclParsing, OutputSignedImplicitTypeKindDefaultsToNet) {
  auto r = Parse("module m(output signed [5:0] x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
  EXPECT_TRUE(port.data_type.is_net);
  EXPECT_TRUE(port.data_type.is_signed);
}

TEST(PortDeclParsing, OutputExplicitLogicKindDefaultsToVar) {
  auto r = Parse("module m(output logic x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
  EXPECT_FALSE(port.data_type.is_net);
}

TEST(PortDeclParsing, RefKindIsAlwaysVariable) {
  auto r = Parse("module m(ref [5:0] x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kRef);
  EXPECT_FALSE(port.data_type.is_net);
}

TEST(PortDeclParsing, InputVarOmittedTypeDefaultsToVarLogic) {
  auto r = Parse("module m(input var x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
  EXPECT_FALSE(port.data_type.is_net);
}

TEST(PortDeclParsing, InputVarIntegerIsVariable) {
  auto r = Parse("module m(input var integer x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInput);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kInteger);
  EXPECT_FALSE(port.data_type.is_net);
}

TEST(PortDeclParsing, AllOmittedSubsequentInheritsAll) {
  auto r = Parse("module m(wire x, y[7:0]); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& ports = r.cu->modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[0].direction, Direction::kInout);
  EXPECT_EQ(ports[0].data_type.kind, DataTypeKind::kWire);
  EXPECT_TRUE(ports[0].data_type.is_net);
  EXPECT_EQ(ports[1].direction, Direction::kInout);
  EXPECT_EQ(ports[1].data_type.kind, DataTypeKind::kWire);
  EXPECT_TRUE(ports[1].data_type.is_net);
  EXPECT_EQ(ports[1].name, "y");
  EXPECT_FALSE(ports[1].unpacked_dims.empty());
}

TEST(PortDeclParsing, AllOmittedSubsequentInheritsRef) {
  auto r = Parse("module m(ref [5:0] x, y); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& ports = r.cu->modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[1].direction, Direction::kRef);
  EXPECT_EQ(ports[1].data_type.kind, DataTypeKind::kLogic);
  EXPECT_FALSE(ports[1].data_type.is_net);
  EXPECT_NE(ports[1].data_type.packed_dim_left, nullptr);
}

TEST(PortDeclParsing, UnpackedDimsNotInheritedFromPrevious) {
  auto r = Parse("module m(ref x [5:0], y); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& ports = r.cu->modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_FALSE(ports[0].unpacked_dims.empty());
  EXPECT_TRUE(ports[1].unpacked_dims.empty());
  EXPECT_EQ(ports[1].direction, Direction::kRef);
  EXPECT_EQ(ports[1].data_type.kind, DataTypeKind::kLogic);
}

TEST(PortDeclParsing, OmittedDirectionOnSubsequentInherits) {
  auto r = Parse("module m(input var integer x, wire y); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& ports = r.cu->modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[0].direction, Direction::kInput);
  EXPECT_EQ(ports[1].direction, Direction::kInput);
  EXPECT_EQ(ports[1].data_type.kind, DataTypeKind::kWire);
  EXPECT_TRUE(ports[1].data_type.is_net);
}

TEST(PortDeclParsing, NewDirectionResetsKindAndType) {
  auto r = Parse("module m(output var x, input y); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& ports = r.cu->modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[0].direction, Direction::kOutput);
  EXPECT_FALSE(ports[0].data_type.is_net);
  EXPECT_EQ(ports[1].direction, Direction::kInput);
  EXPECT_EQ(ports[1].data_type.kind, DataTypeKind::kLogic);
  EXPECT_TRUE(ports[1].data_type.is_net);
}

TEST(PortDeclParsing, ExplicitTypeOnSubsequentUsesOutputVarRule) {
  auto r = Parse("module m(output signed [5:0] x, integer y); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& ports = r.cu->modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[0].direction, Direction::kOutput);
  EXPECT_TRUE(ports[0].data_type.is_net);
  EXPECT_EQ(ports[1].direction, Direction::kOutput);
  EXPECT_EQ(ports[1].data_type.kind, DataTypeKind::kInteger);
  EXPECT_FALSE(ports[1].data_type.is_net);
}

TEST(PortDeclParsing, TypeChangeOnSubsequentResetsToLogic) {
  auto r = Parse("module m(integer x, signed [5:0] y); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& ports = r.cu->modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[0].data_type.kind, DataTypeKind::kInteger);
  EXPECT_EQ(ports[1].direction, Direction::kInout);
  EXPECT_EQ(ports[1].data_type.kind, DataTypeKind::kLogic);
  EXPECT_TRUE(ports[1].data_type.is_signed);
  EXPECT_TRUE(ports[1].data_type.is_net);
}

TEST(PortDeclParsing, ExplicitPortInheritsOnlyDirection) {
  auto r = Parse(
      "module m(input integer p_a, .p_b(s_b), p_c);\n"
      "  logic [5:0] s_b;\n"
      "endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& ports = r.cu->modules[0]->ports;
  ASSERT_EQ(ports.size(), 3u);
  EXPECT_EQ(ports[0].direction, Direction::kInput);
  EXPECT_EQ(ports[0].data_type.kind, DataTypeKind::kInteger);
  EXPECT_EQ(ports[0].name, "p_a");
  EXPECT_EQ(ports[1].direction, Direction::kInput);
  EXPECT_EQ(ports[1].name, "p_b");
  EXPECT_NE(ports[1].port_expr, nullptr);
  EXPECT_EQ(ports[2].direction, Direction::kInput);
  EXPECT_EQ(ports[2].data_type.kind, DataTypeKind::kLogic);
  EXPECT_TRUE(ports[2].data_type.is_net);
  EXPECT_EQ(ports[2].name, "p_c");
}

TEST(PortDeclParsing, VarOnlyFirstPortDefaultsToInoutVariable) {
  auto r = Parse("module m(var x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_FALSE(r.cu->modules[0]->is_non_ansi_ports);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInout);
  EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
  EXPECT_FALSE(port.data_type.is_net);
}

TEST(PortDeclParsing, InterconnectPortGetsNoLogicDataType) {
  auto r = Parse("module m(interconnect x); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& port = r.cu->modules[0]->ports[0];
  EXPECT_EQ(port.direction, Direction::kInout);
  EXPECT_TRUE(port.data_type.is_interconnect);
  EXPECT_NE(port.data_type.kind, DataTypeKind::kLogic);
}

TEST(PortDeclParsing, SubsequentPortInheritsInterconnect) {
  auto r = Parse("module m(interconnect x, y); endmodule");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& ports = r.cu->modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_TRUE(ports[0].data_type.is_interconnect);
  EXPECT_EQ(ports[1].direction, Direction::kInout);
  EXPECT_TRUE(ports[1].data_type.is_interconnect);
  EXPECT_EQ(ports[1].name, "y");
}

TEST(PortDeclParsing, AnImplicitTypeTakesEveryPackedDimension) {
  struct Header {
    const char* ports;
    Direction direction;
    bool is_net;
    size_t further;
  };
  for (const Header& each :
       {Header{"input [1:0][3:0] a", Direction::kInput, true, 1},
        Header{"output [1:0][3:0] a", Direction::kOutput, true, 1},
        Header{"inout [1:0][3:0] a", Direction::kInout, true, 1},
        Header{"ref [1:0][3:0] a", Direction::kRef, false, 1},
        Header{"[1:0][3:0] a", Direction::kInout, true, 1},
        Header{"output q, [1:0][3:0] a", Direction::kOutput, true, 1},
        Header{"input [1:0][3:0] q, a", Direction::kInput, true, 1},
        Header{"input [1:0][2:0][3:0] a", Direction::kInput, true, 2},
        Header{"input [1:0] a", Direction::kInput, true, 0},
        Header{"input signed [1:0][3:0] a", Direction::kInput, true, 1},
        Header{"input var [1:0][3:0] a", Direction::kInput, false, 1}}) {
    SCOPED_TRACE(each.ports);
    auto r =
        Parse(std::format("module m({0}); endmodule\n"
                          "interface i({0}); endinterface\n"
                          "program p({0}); endprogram\n",
                          each.ports));
    EXPECT_FALSE(r.has_errors);
    for (const ModuleDecl* decl :
         {r.cu->modules[0], r.cu->interfaces[0], r.cu->programs[0]}) {
      const PortDecl& port = decl->ports.back();
      EXPECT_EQ(port.name, "a");
      EXPECT_EQ(port.direction, each.direction);
      EXPECT_EQ(port.data_type.is_net, each.is_net);
      EXPECT_EQ(port.data_type.kind, DataTypeKind::kLogic);
      ASSERT_NE(port.data_type.packed_dim_left, nullptr);
      EXPECT_EQ(port.data_type.packed_dim_left->int_val, 1u);
      EXPECT_EQ(port.data_type.extra_packed_dims.size(), each.further);
    }
  }
}

TEST(PortDeclParsing, APackedDimensionOfOneNumberIsRejected) {
  auto first = Parse("module m(input [8] a); endmodule\n");
  EXPECT_TRUE(ReportedError(first.diags, "expected ':', got ']'", 1, "7.4.1"));
  auto second = Parse("module m(input [1:0][8] a); endmodule\n");
  EXPECT_TRUE(ReportedError(second.diags, "expected identifier, got '['", 1,
                            "23.2.2.2"));
}

}  // namespace
