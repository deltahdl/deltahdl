#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>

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
             "endmodule\n"
             "module top;\n"
             "  bus_if b();\n"
             "  mid m(.port_b(b));\n"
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
     AWildcardConnectsTheParentsInterfacePort) {
  const std::string kInterfaces =
      "interface ifc; logic s; modport m(input s); endinterface\n"
      "interface other; endinterface\n"
      "module child(ifc p); endmodule\n"
      "module taker(ifc p[2]); endmodule\n";
  EXPECT_TRUE(ElabOk(kInterfaces +
                     "module mid(ifc p); child u(.*); endmodule\n"
                     "module top; ifc i(); mid m(i); endmodule\n"));
  EXPECT_TRUE(ElabOk(kInterfaces +
                     "module mid(ifc.m p); child u(.*); endmodule\n"
                     "module top; ifc i(); mid m(i); endmodule\n"));
  EXPECT_TRUE(ElabOk(kInterfaces +
                     "module mid(interface p); child u(.*); endmodule\n"
                     "module top; ifc i(); mid m(.p(i)); endmodule\n"));
  EXPECT_TRUE(ElabOk(kInterfaces +
                     "module mid(ifc p[2]); taker u(.*); endmodule\n"
                     "module top; ifc i[2](); mid m(i); endmodule\n"));
  EXPECT_TRUE(ElabOk(kInterfaces +
                     "module mid(ifc p);\n  if (1) begin : g\n"
                     "    child u(.*);\n  end\nendmodule\n"
                     "module top; ifc i(); mid m(i); endmodule\n"));
  ElabFixture f;
  ElaborateSrc(kInterfaces +
                   "module mid(other p); child u(.*); endmodule\n"
                   "module top; other i(); mid m(i); endmodule\n",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' requires interface type 'ifc' "
                            "but is connected to instance of type 'other'",
                            5, "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration,
     AWildcardJudgesALikeNamedVariableAsTheConnection) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic s; endinterface\n"
      "module child(ifc p); endmodule\n"
      "module top;\n"
      "  logic p;\n"
      "  child u(.*);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' must be connected to an "
                            "interface instance or interface port",
                            5, "23.3.3.4"));
}

TEST(InterfacePortConnectionRulesElaboration,
     ANamedInterfacePortTakesTheParentsGenericInterfacePort) {
  EXPECT_TRUE(
      ElabOk("interface ifc; logic s; endinterface\n"
             "module child(ifc p); endmodule\n"
             "module mid(interface g); child u(.p(g)); endmodule\n"
             "module top; ifc i(); mid m(.g(i)); endmodule\n"));
}

constexpr const char* kNoSingleInterface =
    "the connection of interface port 'p' names no single interface instance "
    "or interface port";

void ExpectNoSingleInterfaceWhereMarked(const std::string& source) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f, "top");
  const auto& diags = f.diag.Diagnostics();
  const MarkedLines kLines = LinesMarked(source, "// illegal", "// legal");
  for (const uint32_t kLine : kLines.reported) {
    EXPECT_TRUE(ReportedError(diags, kNoSingleInterface, kLine, "23.3.3.4"))
        << kLine;
  }
  for (const uint32_t kLine : kLines.accepted)
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
}

TEST(InterfaceArrayActual, OneThatNamesNoSingleInstanceIsReported) {
  for (const char* header : {"ifc", "interface"}) {
    ExpectNoSingleInterfaceWhereMarked(std::format(
        "interface ifc; logic s; modport mp(input s); endinterface\n"
        "module leaf({} p); endmodule\n"
        "module top;\n"
        "  int v;\n"
        "  ifc b(), bc(), ia[2](), i[2][3:2]();\n"
        "  leaf a0(.p(i[0]));  // illegal\n"
        "  leaf a1(.p(ia));  // illegal\n"
        "  leaf a2(i);  // illegal\n"
        "  leaf a3(.p(b[0]));  // illegal\n"
        "  leaf a4(.p(ia[2]));  // illegal\n"
        "  leaf a5(.p(i[0][1]));  // illegal\n"
        "  leaf a6(.p(i[0][2][0]));  // illegal\n"
        "  leaf a7(.p(ia[v]));  // illegal\n"
        "  leaf a8(.p(i[1].mp));  // illegal\n"
        "  leaf a9[2](.p(ia[5]));  // illegal\n"
        "  leaf c0(.p(i[0][3]));  // legal\n"
        "  leaf c1(.p(i[1][2].mp));  // legal\n"
        "  leaf c2(.p(bc));  // legal\n"
        "  leaf c3[2](.p(ia));  // legal\n"
        "  leaf c4[2](.p(i[0]));  // legal\n"
        "  leaf c5[2](.p(ia[1]));  // legal\n"
        "endmodule\n",
        header));
  }
}

TEST(InterfaceArrayActual, OneOfAnArrayPortIsHeldToItsDimensions) {
  ExpectNoSingleInterfaceWhereMarked(
      "interface ifc; logic s; endinterface\n"
      "module leaf(ifc p); endmodule\n"
      "module mid(ifc q[1:2], ifc g);\n"
      "  leaf a0(.p(q));  // illegal\n"
      "  leaf a1(.p(q[0]));  // illegal\n"
      "  leaf a2(.p(q[3]));  // illegal\n"
      "  leaf a3(.p(g[0]));  // illegal\n"
      "  leaf a4(.p(q[1][0]));  // illegal\n"
      "  leaf c0(.p(q[2]));  // legal\n"
      "  leaf c1(.p(g));  // legal\n"
      "  leaf c2[2](.p(q));  // legal\n"
      "  leaf c3[2](.p(q[1]));  // legal\n"
      "endmodule\n"
      "module top; ifc ia[2](), b(); mid m(ia, b); endmodule\n");
}

TEST(InterfaceArrayActual, AWildcardThatFindsAWholeArrayIsReported) {
  ExpectNoSingleInterfaceWhereMarked(
      "interface ifc; logic s; endinterface\n"
      "module leaf(ifc p); endmodule\n"
      "module good; ifc p(); leaf u(.*); endmodule  // legal\n"
      "module top;\n"
      "  ifc p[2]();\n"
      "  good g();\n"
      "  leaf u(.*);  // illegal\n"
      "endmodule\n");
}

TEST(InterfaceArrayActual, ABoundInstancesActualIsHeldToItToo) {
  ExpectNoSingleInterfaceWhereMarked(
      "interface ifc; logic s; endinterface\n"
      "module leaf(ifc p); endmodule\n"
      "module mid(ifc p[2]); endmodule\n"
      "module host; ifc ia[2](), b(); endmodule\n"
      "module top; ifc ia[2](); mid m(ia); host h(); endmodule\n"
      "bind host leaf a0(.p(ia[2]));  // illegal\n"
      "bind host leaf a1(.p(b[0]));  // illegal\n"
      "bind mid leaf a2(.p(p[2]));  // illegal\n"
      "bind mid leaf a3(.p(p));  // illegal\n"
      "bind mid leaf a4(.*);  // illegal\n"
      "bind host leaf c0(.p(ia[1]));  // legal\n"
      "bind mid leaf c1(.p(p[1]));  // legal\n");
}

TEST(InterfaceArrayActual, AnUnknownModuleBesideTheArrayHidesNoReport) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic s; endinterface\n"
      "module leaf(ifc p); endmodule\n"
      "module top;\n"
      "  nosuch n();\n"
      "  ifc ia[2]();\n"
      "  leaf u(.p(ia));\n"
      "endmodule\n"
      "bind top leaf v(.p(ia[1]));\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "unknown module 'nosuch'", 4,
                            "23.3.2"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kNoSingleInterface, 6, "23.3.3.4"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 8));
}

TEST(InterfaceArrayActual, AnElementIsHeldToThePortsInterfaceType) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic s; endinterface\n"
      "interface other; logic s; endinterface\n"
      "module leaf(ifc p); endmodule\n"
      "module mid(other q[2]); leaf u(.p(q[1])); endmodule\n"
      "module top;\n"
      "  other o[2](); ifc ia[2]();\n"
      "  leaf v(.p(o[0]));\n"
      "  leaf w(.p(ia[0]));\n"
      "  mid m(o);\n"
      "endmodule\n",
      f, "top");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "interface port 'p' requires interface type 'ifc' but is "
                 "connected to instance of type 'other'",
                 {4, 7}, "23.3.3.4");
  ExpectNoErrorOn(f.diag.Diagnostics(), {8, 9});
}

TEST(InterfacePortConnectionRulesElaboration,
     ANetDeclaredBelowItsUseOnAnInterfacePortIsReportedTwice) {
  ElabFixture f;
  ElaborateSrc(R"(interface ifc; int a = 4; endinterface
module one(ifc p); initial #1 $display("%0d", p.a); endmodule
module t;
  one u(r);
  wire r;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' must be connected to an "
                            "interface instance or interface port",
                            4, "23.3.3.4"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 'r'", 5, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(InterfacePortConnectionRulesElaboration,
     AWildcardGivesAnInterfacePortNoLikeNamedVariable) {
  ElabFixture f;
  ElaborateSrc(R"(interface ifc; logic r; endinterface
module c(ifc p); endmodule
module t; logic p; c u(.*); endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' must be connected to an "
                            "interface instance or interface port",
                            3, "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InterfacePortConnectionRulesElaboration,
     AnImplicitNameGivesAnInterfacePortNoLikeNamedVariable) {
  ElabFixture f;
  ElaborateSrc(R"(interface ifc; logic r; endinterface
module c(ifc p); endmodule
module t; logic p; c u(.p); endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.p' requires equivalent data types", 3,
      "23.3.2.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' must be connected to an "
                            "interface instance or interface port",
                            3, "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(DriversBehindAPortJoinedToNothing, OnlyTheUnconnectedPortIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
endinterface
module mid(interface b);
  assign b.o = 1;
  assign b.o = 0;
endmodule
module t;
  mid m();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'b' of module 'mid' cannot be left unconnected", 9,
      "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(DriversBehindAPortJoinedToNothing,
     OnlyTheConnectionToAVariableIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
endinterface
module mid(bus b);
  assign b.o = 1;
  assign b.o = 0;
endmodule
module t;
  logic q;
  mid m(q);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'b' must be connected to an "
                            "interface instance or interface port",
                            10, "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InterfacePortOfATopLevelModule, ANamedOneIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
endinterface
module mid(bus b);
  assign b.o = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'b' of module 'mid' cannot be left unconnected", 4,
      "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InterfacePortOfATopLevelModule, AGenericOneIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
endinterface
module mid(interface b);
  assign b.o = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'b' of module 'mid' cannot be left unconnected", 4,
      "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InterfacePortOfATopLevelModule, OneWithAModportIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
  modport mp(output o);
endinterface
module mid(bus.mp b);
  assign b.o = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'b' of module 'mid' cannot be left unconnected", 5,
      "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InterfacePortOfATopLevelModule, AnArrayOfThemIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
endinterface
module mid(bus b [2]);
  assign b[0].o = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'b' of module 'mid' cannot be left unconnected", 4,
      "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InterfacePortOfATopLevelModule, OneOfAProgramIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
endinterface
program pr(bus b);
  initial $display("%b", b.o);
endprogram
module t;
endmodule
)",
               f, "pr");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'b' of module 'pr' cannot be left unconnected", 4,
      "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InterfacePortOfATopLevelModule, AModuleInABlockLeftOutIsNone) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
endinterface
module mid(bus b);
  assign b.o = 1;
endmodule
module t;
  bus i();
  if (0) begin : g
    mid m(i);
  end
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
