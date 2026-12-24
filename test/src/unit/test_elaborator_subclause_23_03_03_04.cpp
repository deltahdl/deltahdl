#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(InterfacePortConnectionRulesElaboration,
     GenericInterfacePortConnectedToInterfaceInstance) {
  EXPECT_TRUE(
      ElabOk("interface bus_if;\n"
             "  logic data;\n"
             "endinterface\n"
             "module child(interface port_a);\n"
             "endmodule\n"
             "module top;\n"
             "  bus_if inst();\n"
             "  child u(.port_a(inst));\n"
             "endmodule\n"));
}

TEST(InterfacePortConnectionRulesElaboration,
     GenericInterfacePortConnectedToDistinctInterfaceType) {
  EXPECT_TRUE(
      ElabOk("interface bus_if;\n"
             "  logic data;\n"
             "endinterface\n"
             "interface other_if;\n"
             "  logic data;\n"
             "endinterface\n"
             "module child(interface port_a);\n"
             "endmodule\n"
             "module top;\n"
             "  other_if inst();\n"
             "  child u(.port_a(inst));\n"
             "endmodule\n"));
}

TEST(InterfacePortConnectionRulesElaboration,
     InterfacePortConnectedToHigherLevelInterfacePort) {
  EXPECT_TRUE(
      ElabOk("interface bus_if;\n"
             "  logic data;\n"
             "endinterface\n"
             "module child(interface port_a);\n"
             "endmodule\n"
             "module mid(interface port_b);\n"
             "  child u(.port_a(port_b));\n"
             "endmodule\n"));
}

TEST(InterfacePortConnectionRulesElaboration,
     InterfacePortConnectedToNetErrors) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus_if;\n"
      "  logic data;\n"
      "endinterface\n"
      "module child(interface port_a);\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  child u(.port_a(w));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'port_a' must be connected to an interface instance or "
      "interface port",
      8, "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration,
     InterfacePortConnectedToExpressionErrors) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus_if;\n"
      "  logic data;\n"
      "endinterface\n"
      "module child(interface port_a);\n"
      "endmodule\n"
      "module top;\n"
      "  logic x;\n"
      "  child u(.port_a(x + 1));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'port_a' must be connected to an interface instance or "
      "interface port",
      8, "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration,
     ExpressionConnectedToAPortReachedByAPatternErrors) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus_if;\n"
      "  int ia [2];\n"
      "endinterface\n"
      "module child(bus_if port_a);\n"
      "  initial port_a.ia = '{1, 2};\n"
      "endmodule\n"
      "module top;\n"
      "  logic x;\n"
      "  child u(.port_a(x + 1));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'port_a' must be connected to an interface instance or "
      "interface port",
      9, "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration,
     EmptyConnectionOfAPortReachedByAPatternErrors) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus_if;\n"
      "  int ia [2];\n"
      "endinterface\n"
      "module child(bus_if port_a);\n"
      "  initial port_a.ia = '{1, 2};\n"
      "endmodule\n"
      "module top;\n"
      "  child u(.port_a());\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'port_a' of module 'child' cannot "
                            "be left unconnected",
                            8, "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration, UnconnectedInterfacePortErrors) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus_if;\n"
      "  logic data;\n"
      "endinterface\n"
      "module child(interface port_a);\n"
      "endmodule\n"
      "module top;\n"
      "  child u();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'port_a' of module 'child' cannot "
                            "be left unconnected",
                            7, "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration,
     NamedInterfacePortConnectedToSameType) {
  EXPECT_TRUE(
      ElabOk("interface bus_if;\n"
             "  logic data;\n"
             "endinterface\n"
             "module child(bus_if port_a);\n"
             "endmodule\n"
             "module top;\n"
             "  bus_if inst();\n"
             "  child u(.port_a(inst));\n"
             "endmodule\n"));
}

TEST(InterfacePortConnectionRulesElaboration,
     NamedInterfacePortConnectedToDifferentTypeErrors) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus_if;\n"
      "  logic data;\n"
      "endinterface\n"
      "interface other_if;\n"
      "  logic data;\n"
      "endinterface\n"
      "module child(bus_if port_a);\n"
      "endmodule\n"
      "module top;\n"
      "  other_if inst();\n"
      "  child u(.port_a(inst));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'port_a' requires interface type "
                            "'bus_if' but is connected to instance of type "
                            "'other_if'",
                            11, "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration,
     NamedInterfacePortConnectedByPositionToSameType) {
  EXPECT_TRUE(
      ElabOk("interface bus_if;\n"
             "  logic data;\n"
             "endinterface\n"
             "module child(bus_if port_a);\n"
             "endmodule\n"
             "module top;\n"
             "  bus_if inst();\n"
             "  child u(inst);\n"
             "endmodule\n"));
}

TEST(InterfacePortConnectionRulesElaboration,
     NamedInterfacePortConnectedByPositionToDifferentTypeErrors) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus_if;\n"
      "  logic data;\n"
      "endinterface\n"
      "interface other_if;\n"
      "  logic data;\n"
      "endinterface\n"
      "module child(bus_if port_a);\n"
      "endmodule\n"
      "module top;\n"
      "  other_if inst();\n"
      "  child u(inst);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'port_a' requires interface type "
                            "'bus_if' but is connected to instance of type "
                            "'other_if'",
                            11, "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration,
     APackagesTypeNamedLikeAnInterfaceIsNoInterfacePort) {
  EXPECT_TRUE(
      ElabOk("package p; typedef logic [3:0] ifc; endpackage\n"
             "interface ifc; logic s; endinterface\n"
             "module leaf(output p::ifc v); endmodule\n"
             "module top; leaf u(); endmodule\n"));
}

TEST(InterfacePortConnectionRulesElaboration,
     ASelectOfAVectorIsNoInterfaceInstance) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic s; endinterface\n"
      "module leaf(ifc p); endmodule\n"
      "module top;\n"
      "  logic [3:0] d;\n"
      "  logic [1:0] e [2];\n"
      "  leaf u(.p(d[1:0]));\n"
      "  leaf v(.p(e[0][1]));\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "interface port 'p' must be connected to an interface "
                 "instance or interface port",
                 {6, 7}, "23.3.3.4");
}

TEST(InterfacePortConnectionRulesElaboration,
     ADataPortWhoseTypeIsNamedLikeAnInterfaceTakesAnotherInterfacesMember) {
  EXPECT_TRUE(
      ElabOk("package p; typedef logic [3:0] ifc; endpackage\n"
             "interface ifc; logic s; endinterface\n"
             "interface bus; logic [3:0] d; endinterface\n"
             "module leaf(input p::ifc v); endmodule\n"
             "module top;\n"
             "  bus b();\n"
             "  leaf u(.v(b.d));\n"
             "endmodule\n"));
}

TEST(InterfacePortConnectionRulesElaboration,
     APortAfterAnInterfacePortIsOneOnlyIfItsTypeNamesAnInterface) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p; typedef logic [3:0] ifc; endpackage\n"
      "typedef logic [3:0] word_t;\n"
      "typedef logic [3:0] other;\n"
      "module other; endmodule\n"
      "interface ifc; logic s; endinterface\n"
      "module leaf(ifc q, p::ifc v, word_t w, other x); endmodule\n"
      "module top;\n"
      "  ifc b();\n"
      "  leaf u(.q(b));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& children = design->top_modules[0]->children;
  ASSERT_EQ(children.size(), 2u);
  const auto& ports = children[1].resolved->ports;
  ASSERT_EQ(ports.size(), 4u);
  EXPECT_TRUE(ports[0].is_interface_port);
  EXPECT_FALSE(ports[1].is_interface_port);
  EXPECT_FALSE(ports[2].is_interface_port);
  EXPECT_FALSE(ports[3].is_interface_port);
}

TEST(InterfacePortConnectionRulesElaboration,
     AWildcardWithNoLikeNamedInstanceLeavesTheInterfacePortUnconnected) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic s; endinterface\n"
      "module child(ifc p); endmodule\n"
      "module top;\n"
      "  child u(.*);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'p' of module 'child' cannot be left unconnected", 4,
      "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration,
     ANamedInterfacePortTakesTheParentsGenericInterfacePort) {
  EXPECT_TRUE(
      ElabOk("interface ifc; logic s; endinterface\n"
             "module child(ifc p); endmodule\n"
             "module mid(interface g); child u(.p(g)); endmodule\n"
             "module top; ifc i(); mid m(.g(i)); endmodule\n"));
}

}  // namespace
