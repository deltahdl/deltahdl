#include <gtest/gtest.h>

#include <string>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace {

TEST(InterfaceModport, InterfaceWithModportElaborates) {
  EXPECT_TRUE(
      ElabOk("interface bus;\n"
             "  logic data;\n"
             "  modport master(output data);\n"
             "endinterface\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceModport, MultipleModportsElaborate) {
  EXPECT_TRUE(
      ElabOk("interface bus;\n"
             "  logic data;\n"
             "  modport master(output data);\n"
             "  modport slave(input data);\n"
             "endinterface\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceModport, ModuleWithNamedInterfacePortAndModportElaborates) {
  EXPECT_TRUE(
      ElabOk("interface bus;\n"
             "  logic data;\n"
             "  modport master(output data);\n"
             "endinterface\n"
             "module m(bus.master b);\n"
             "endmodule\n"
             "module top;\n"
             "  bus i();\n"
             "  m u(i);\n"
             "endmodule\n"));
}

TEST(InterfaceModport, ModuleWithGenericInterfacePortAndModportElaborates) {
  EXPECT_TRUE(
      ElabOk("interface bus;\n"
             "  logic data;\n"
             "  modport master(output data);\n"
             "endinterface\n"
             "module m(interface.master b);\n"
             "endmodule\n"
             "module top;\n"
             "  bus i();\n"
             "  m u(.b(i));\n"
             "endmodule\n"));
}

TEST(InterfaceModportNames, ModportNameNotDeclaredByInterfaceErrors) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic data;\n"
      "  modport master(output missing);\n"
      "endinterface\n"
      "module top;\n"
      "  bus i();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "modport 'master' references 'missing', which "
                            "interface 'bus' does not declare",
                            3, "25.5"));
}

TEST(InterfaceModportNames, ModportNameMayBeAnInterfacePort) {
  EXPECT_TRUE(
      ElabOk("interface bus(input logic clk);\n"
             "  logic data;\n"
             "  modport master(input clk, output data);\n"
             "endinterface\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceModportNames, ModportNamesFromCommaDeclarationResolve) {
  EXPECT_TRUE(
      ElabOk("interface bus;\n"
             "  logic a, b;\n"
             "  modport master(input a, output b);\n"
             "endinterface\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceModportAgreement,
     HeaderAndConnectionSelectSameModportElaborates) {
  EXPECT_TRUE(
      ElabOk("interface bus_if;\n"
             "  logic data;\n"
             "  modport master(output data);\n"
             "  modport slave(input data);\n"
             "endinterface\n"
             "module child(bus_if.slave port_a);\n"
             "endmodule\n"
             "module top;\n"
             "  bus_if inst();\n"
             "  child u(.port_a(inst.slave));\n"
             "endmodule\n"));
}

TEST(InterfaceModportAgreement,
     HeaderAndConnectionSelectDifferentModportsErrors) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus_if;\n"
      "  logic data;\n"
      "  modport master(output data);\n"
      "  modport slave(input data);\n"
      "endinterface\n"
      "module child(bus_if.master port_a);\n"
      "endmodule\n"
      "module top;\n"
      "  bus_if inst();\n"
      "  child u(.port_a(inst.slave));\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'port_a' selects modport 'master' in the module header "
      "but 'slave' in the instance connection; both shall name the same "
      "modport",
      10, "25.5"));
}

TEST(InterfaceModportAgreement, ModportSelectedOnlyInHeaderElaborates) {
  EXPECT_TRUE(
      ElabOk("interface bus_if;\n"
             "  logic data;\n"
             "  modport slave(input data);\n"
             "endinterface\n"
             "module child(bus_if.slave port_a);\n"
             "endmodule\n"
             "module top;\n"
             "  bus_if inst();\n"
             "  child u(.port_a(inst));\n"
             "endmodule\n"));
}

TEST(InterfaceModportAccess, ListedMemberIsAccessibleThroughModport) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  always @(*) x = b.status;\n"
      "endmodule\n"
      "module top;\n"
      "  bus i();\n"
      "  child u(i);\n"
      "endmodule\n",
      f, "top");
  EXPECT_FALSE(f.has_errors);
}

TEST(InterfaceModportAccess, UnlistedMemberIsInaccessibleThroughModport) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  always @(*) x = b.secret;\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master' of interface 'bus'",
      7, "25.5"));
}

TEST(InterfaceModportAccess, ListedNetMemberIsAccessibleThroughModport) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  wire ctrl, status;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  always @(*) x = b.status;\n"
      "endmodule\n"
      "module top;\n"
      "  bus i();\n"
      "  child u(i);\n"
      "endmodule\n",
      f, "top");
  EXPECT_FALSE(f.has_errors);
}

TEST(InterfaceModportAccess, UnlistedNetMemberIsInaccessibleThroughModport) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  wire ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  always @(*) x = b.secret;\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master' of interface 'bus'",
      7, "25.5"));
}

TEST(InterfaceModportAgreement,
     ConnectionSelectsModportWithPlainHeaderElaborates) {
  EXPECT_TRUE(
      ElabOk("interface bus_if;\n"
             "  logic data;\n"
             "  modport slave(input data);\n"
             "endinterface\n"
             "module child(bus_if port_a);\n"
             "endmodule\n"
             "module top;\n"
             "  bus_if inst();\n"
             "  child u(.port_a(inst.slave));\n"
             "endmodule\n"));
}

TEST(InterfaceDefaultAccess, ModportlessInterfacePortPermitsNetMemberAccess) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  wire ctrl, status;\n"
      "endinterface\n"
      "module child(bus b);\n"
      "  logic x;\n"
      "  always @(*) x = b.status;\n"
      "endmodule\n"
      "module top;\n"
      "  bus i();\n"
      "  child u(i);\n"
      "endmodule\n",
      f, "top");
  EXPECT_FALSE(f.has_errors);
}

TEST(InterfaceDefaultAccess, ModportlessInterfacePortPermitsMemberAccess) {
  ElabFixture f;
  ElaborateSrc(
      "interface simple_bus(input logic clk);\n"
      "  logic req, gnt;\n"
      "endinterface\n"
      "module memMod(simple_bus a);\n"
      "  logic avail;\n"
      "  always @(posedge a.clk) a.gnt <= a.req & avail;\n"
      "endmodule\n"
      "module top;\n"
      "  logic clk = 0;\n"
      "  simple_bus b(clk);\n"
      "  memMod m(b);\n"
      "endmodule\n",
      f, "top");
  EXPECT_FALSE(f.has_errors);
}

TEST(InterfaceModportAccess, UnlistedMemberNames25_5) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  always @(*) x = b.secret;\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master'", 7, "25.5"));
}

TEST(InterfaceModportNames, UndeclaredModportNameNames25_5) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic data;\n"
      "  modport master(output missing);\n"
      "endinterface\n"
      "module top;\n"
      "  bus i();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "which interface 'bus'", 3, "25.5"));
}

TEST(InterfaceModportAccess, UnlistedMemberInForkArmIsInaccessible) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  initial fork\n"
      "    x = b.secret;\n"
      "  join\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master' of interface 'bus'",
      8, "25.5"));
}

TEST(InterfaceModportAccess, UnlistedMemberInForInitializationIsInaccessible) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  int i;\n"
      "  initial for (x = b.secret; i < 1; i = i + 1) ;\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master' of interface 'bus'",
      8, "25.5"));
}

TEST(InterfaceModportAccess, UnlistedMemberInForStepIsInaccessible) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  int i;\n"
      "  initial for (i = 0; i < 1; x = b.secret) ;\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master' of interface 'bus'",
      8, "25.5"));
}

TEST(InterfaceModportAccess, UnlistedMemberInAssertionPassStmtIsInaccessible) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  initial assert (1) x = b.secret;\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master' of interface 'bus'",
      7, "25.5"));
}

TEST(InterfaceModportAccess, UnlistedMemberInAssertionFailStmtIsInaccessible) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  initial assert (1) else x = b.secret;\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master' of interface 'bus'",
      7, "25.5"));
}

TEST(InterfaceModportAccess, UnlistedMemberInRandcaseItemIsInaccessible) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  initial randcase\n"
      "    1 : x = b.secret;\n"
      "  endcase\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master' of interface 'bus'",
      8, "25.5"));
}

TEST(InterfaceModportAccess,
     UnlistedMemberInRandsequenceCodeBlockIsInaccessible) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic ctrl, status, secret;\n"
      "  modport master(input status, output ctrl);\n"
      "endinterface\n"
      "module child(bus.master b);\n"
      "  logic x;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { x = b.secret; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f, "child");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'secret' is not accessible through modport 'master' of interface 'bus'",
      9, "25.5"));
}

TEST(InterfaceModport, NestedInterfaceModportNamingOuterSignalIsError) {
  ElabFixture f;
  ElaborateSrc(
      "interface i;\n"
      "  wire x, y;\n"
      "  interface illegal_i;\n"
      "    wire a, b, c, d;\n"
      "    modport initiator(input a, b, x, output c, d, y);\n"
      "  endinterface : illegal_i\n"
      "  illegal_i ii();\n"
      "endinterface : i\n"
      "module top;\n"
      "  i u();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "modport 'initiator' references 'x', which "
                            "interface 'illegal_i' does not declare",
                            5, "25.5"));
}

TEST(InterfaceModportNames, AnElaboratedInterfaceCarriesItsModports) {
  ElabFixture f;
  auto* design = Elaborate(
      "interface ifc;\n"
      "  logic a, b;\n"
      "  modport mp(input a, output b);\n"
      "  modport mq(input b);\n"
      "endinterface\n"
      "module top;\n"
      "  ifc i0();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules[0]->children.size(), 1u);
  const delta::RtlirModule* ifc = design->top_modules[0]->children[0].resolved;
  ASSERT_NE(ifc, nullptr);
  ASSERT_EQ(ifc->modports.size(), 2u);
  EXPECT_EQ(ifc->modports[0]->name, "mp");
  EXPECT_EQ(ifc->modports[0]->ports.size(), 2u);
  EXPECT_EQ(ifc->modports[1]->name, "mq");
}

TEST(InterfaceModportNames, AnElaboratedModuleCarriesNoModports) {
  ElabFixture f;
  auto* design = Elaborate("module top;\nendmodule\n", f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->top_modules[0]->modports.empty());
}

TEST(ModportElaboration, AssigningAModportInputVariableIsRefused) {
  ElabFixture f;
  ElaborateSrc(
      "interface i2; logic [3:0] a; logic c; modport initiator(input a, "
      "output c); endinterface\n"
      "module m(i2.initiator i);\n"
      "  initial begin i.a = 1; i.c = 1; end\n"
      "  assign i.a[0] = 1;\n"
      "endmodule\n"
      "module top; i2 i(); m u1(.i(i)); endmodule\n",
      f, "top");
  for (int line : {3, 4}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "'a' is an input of modport 'initiator' of "
                              "interface 'i2' and cannot be the target of an "
                              "assignment",
                              line, "25.5"));
  }
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "'c' is an input of modport 'initiator' of "
                             "interface 'i2' and cannot be the target of an "
                             "assignment",
                             3, "25.5"));
}

TEST(ModportElaboration, AssigningAModportInputNetIsNotRefused) {
  ElabFixture f;
  ElaborateSrc(
      "interface i4; wire w; modport mp(input w); endinterface\n"
      "module m(i4.mp i); assign i.w = 1; endmodule\n"
      "module top; i4 i(); m u1(.i(i)); endmodule\n",
      f, "top");
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "'w' is an input of modport 'mp' of interface "
                             "'i4' and cannot be the target of an assignment",
                             2, "25.5"));
}

constexpr const char* kConnectionPicksModport =
    "interface bus;\n"
    "  logic s, t;\n"
    "  modport mp(input t);\n"
    "endinterface\n";

TEST(InterfaceModportAccess,
     DISABLED_AModportPickedAtTheConnectionRestrictsAPlainHeader) {
  ElabFixture f;
  ElaborateSrc(std::string(kConnectionPicksModport) +
                   "module child(bus b);\n"
                   "  logic x, y;\n"
                   "  initial x = b.t;\n"
                   "  initial y = b.s;\n"
                   "endmodule\n"
                   "module top;\n"
                   "  bus i();\n"
                   "  child c(.b(i.mp));\n"
                   "endmodule\n",
               f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'s' is not accessible through modport 'mp' of interface 'bus'", 8,
      "25.5"));
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(),
      "'t' is not accessible through modport 'mp' of interface 'bus'", 7,
      "25.5"));
}

TEST(InterfaceModportAccess,
     AModportPickedAtTheConnectionRestrictsAGenericHeader) {
  ElabFixture f;
  ElaborateSrc(std::string(kConnectionPicksModport) +
                   "module child(interface b);\n"
                   "  logic x, y;\n"
                   "  initial x = b.t;\n"
                   "  initial y = b.s;\n"
                   "endmodule\n"
                   "module top;\n"
                   "  bus i();\n"
                   "  child c(i.mp);\n"
                   "endmodule\n",
               f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'s' is not accessible through modport 'mp' of interface 'bus'", 8,
      "25.5"));
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(),
      "'t' is not accessible through modport 'mp' of interface 'bus'", 7,
      "25.5"));
}

TEST(InterfaceModportAccess, AProgramPortRestrictsToTheListedMembers) {
  ElabFixture f;
  ElaborateSrc(std::string(kConnectionPicksModport) +
                   "program pr(bus.mp b);\n"
                   "  logic x, y;\n"
                   "  initial x = b.t;\n"
                   "  initial y = b.s;\n"
                   "endprogram\n"
                   "module top;\n"
                   "  bus i();\n"
                   "  pr p(i);\n"
                   "endmodule\n",
               f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'s' is not accessible through modport 'mp' of interface 'bus'", 8,
      "25.5"));
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(),
      "'t' is not accessible through modport 'mp' of interface 'bus'", 7,
      "25.5"));
}

TEST(ModportElaboration,
     DISABLED_AssigningAnInputPickedAtTheConnectionIsRefused) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus;\n"
      "  logic s, t;\n"
      "  modport mp(input s, output t);\n"
      "endinterface\n"
      "module child(bus b);\n"
      "  initial b.s = 1;\n"
      "  initial b.t = 1;\n"
      "endmodule\n"
      "module top;\n"
      "  bus i();\n"
      "  child c(.b(i.mp));\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'s' is an input of modport 'mp' of interface "
                            "'bus' and cannot be the target of an assignment",
                            6, "25.5"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "'t' is an input of modport 'mp' of interface "
                             "'bus' and cannot be the target of an assignment",
                             7, "25.5"));
}

TEST(ModportElaboration, AssigningThroughAPortSelectingNoModportIsAccepted) {
  EXPECT_TRUE(
      ElabOk("interface bus;\n"
             "  logic s;\n"
             "  modport mp(input s);\n"
             "endinterface\n"
             "module child(bus b);\n"
             "  initial b.s = 1;\n"
             "endmodule\n"
             "module top;\n"
             "  bus i();\n"
             "  child c(.b(i));\n"
             "endmodule\n"));
}

constexpr const char* kTwoModports =
    "interface bus;\n"
    "  logic s;\n"
    "  modport a(input s);\n"
    "  modport b(output s);\n"
    "endinterface\n";

TEST(InterfaceModportAgreement, DifferentModportsByPositionAreReported) {
  ElabFixture f;
  ElaborateSrc(std::string(kTwoModports) +
                   "module child(bus.a p);\n"
                   "endmodule\n"
                   "module top;\n"
                   "  bus i();\n"
                   "  child c(i.b);\n"
                   "  child d(i.a);\n"
                   "endmodule\n",
               f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'p' selects modport 'a' in the module header but 'b' in "
      "the instance connection; both shall name the same modport",
      10, "25.5"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "interface port 'p'", 11, "25.5"));
}

TEST(InterfaceModportAgreement,
     DifferentModportsWithAGenericHeaderAreReported) {
  ElabFixture f;
  ElaborateSrc(std::string(kTwoModports) +
                   "module child(interface.a p);\n"
                   "endmodule\n"
                   "module top;\n"
                   "  bus i();\n"
                   "  child c(.p(i.b));\n"
                   "  child d(.p(i.a));\n"
                   "endmodule\n",
               f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'p' selects modport 'a' in the module header but 'b' in "
      "the instance connection; both shall name the same modport",
      10, "25.5"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "interface port 'p'", 11, "25.5"));
}

constexpr const char* kOneModport =
    "interface bus;\n"
    "  logic s;\n"
    "  modport mp(input s);\n"
    "endinterface\n";

TEST(InterfaceModportNames,
     DISABLED_AConnectionNamingAnUndeclaredModportIsReported) {
  ElabFixture f;
  ElaborateSrc(std::string(kOneModport) +
                   "module child(bus b);\n"
                   "endmodule\n"
                   "module top;\n"
                   "  bus i();\n"
                   "  child c(.b(i.nope));\n"
                   "  child d(.b(i.mp));\n"
                   "endmodule\n",
               f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface 'bus' declares no modport 'nope'", 9,
                            "25.5"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "declares no modport", 10, "25.5"));
}

TEST(InterfaceModportNames,
     DISABLED_AHeaderNamingAnUndeclaredModportIsReported) {
  ElabFixture f;
  ElaborateSrc(std::string(kOneModport) +
                   "module child(bus.nope b);\n"
                   "endmodule\n"
                   "module child2(bus.mp b);\n"
                   "endmodule\n"
                   "module top;\n"
                   "  bus i();\n"
                   "  child c(i);\n"
                   "  child2 c2(i);\n"
                   "endmodule\n",
               f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface 'bus' declares no modport 'nope'", 5,
                            "25.5"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "declares no modport", 7, "25.5"));
}

TEST(InterfaceModportAgreement, ANestedModulesHeaderIsTheOneCompared) {
  EXPECT_TRUE(
      ElabOk("interface ifc;\n"
             "  logic s;\n"
             "  modport a(input s);\n"
             "  modport b(input s);\n"
             "endinterface\n"
             "module leaf(ifc.b p); endmodule\n"
             "module top;\n"
             "  ifc i();\n"
             "  module leaf(ifc.a p); endmodule\n"
             "  module twig(ifc.a p); endmodule\n"
             "  leaf u(.p(i.a));\n"
             "  twig v(.p(i.a));\n"
             "endmodule\n"));
}

TEST(InterfaceModportAgreement, ANestedModulesOtherModportIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc;\n"
      "  logic s;\n"
      "  modport a(input s);\n"
      "  modport b(input s);\n"
      "endinterface\n"
      "module top;\n"
      "  ifc i();\n"
      "  module twig(ifc.a p); endmodule\n"
      "  twig v(.p(i.b));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'p' selects modport 'a' in the module header but 'b' in "
      "the instance connection",
      9, "25.5"));
}

TEST(InterfaceModportAgreement, AnEmptyEscapedModportIsAnotherModport) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc;\n"
      "  logic s;\n"
      "  modport a(input s);\n"
      "  modport \\ (input s);\n"
      "endinterface\n"
      "module leaf(ifc.a p); endmodule\n"
      "module top;\n"
      "  ifc i();\n"
      "  leaf u(.p(i.\\ ));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'p' selects modport 'a' in the module header but '' in "
      "the instance connection",
      9, "25.5"));
}

TEST(InterfaceModportAccess, ASubroutineReachesOnlyTheListedMembers) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus; logic s, t; modport mp(input t); endinterface\n"
      "module m(bus.mp b);\n"
      "  logic r;\n"
      "  task k(virtual bus.mp f);\n"
      "    r = b.s;\n"
      "    r = f.s;\n"
      "    f.t = 1;\n"
      "    r = b.t & f.t;\n"
      "  endtask\n"
      "  function logic g();\n"
      "    return b.s;\n"
      "  endfunction\n"
      "endmodule\n"
      "module n;\n"
      "  function automatic logic h(virtual bus.mp f); return f.s; "
      "endfunction\n"
      "endmodule\n"
      "module top; bus i(); m x(i); n y(); endmodule\n",
      f, "top");
  for (int line : {5, 6, 11, 15}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "'s' is not accessible through modport 'mp' of interface 'bus'", line,
        "25.5"))
        << line;
  }
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'t' is an input of modport 'mp' of interface "
                            "'bus' and cannot be the target of an assignment",
                            7, "25.5"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 8));
}

TEST(InterfaceModportAccess, AMissingModportIsReportedAlone) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic a; modport mp(input a); endinterface\n"
      "module top;\n"
      "  interface bus; logic a; modport mp(input a); endinterface\n"
      "  ifc u(); bus i();\n"
      "  virtual ifc.nomp v = u;\n"
      "  virtual bus.mp w = i;\n"
      "  logic x;\n"
      "  initial begin x = v.a; x = w.a; end\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "modport 'nomp' not found in interface 'ifc'", 5,
                            "25.9"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 8));
}

TEST(InterfaceModportAccess, AnElementsModportConnectsToAGenericHeader) {
  EXPECT_TRUE(
      ElabOk("interface bus; logic d; modport mp(output d); endinterface\n"
             "module m(interface p); initial p.d = 1; endmodule\n"
             "module top; bus i[2](); m u(.p(i[0].mp)); endmodule\n"));
}

TEST(InterfaceModportAccess, AnElementsModportConnectsToANamedHeader) {
  EXPECT_TRUE(
      ElabOk("interface bus; logic d; modport mp(output d); endinterface\n"
             "module m(bus p); initial p.d = 1; endmodule\n"
             "module n(bus.mp p); initial p.d = 1; endmodule\n"
             "module top; bus i[2](); m u(.p(i[0].mp)); n v(i[1].mp); "
             "endmodule\n"));
}

TEST(InterfaceModportAccess, AGenericPortsElementGivesOnlyItsModportsItems) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus; logic s, t; modport mp(input t); endinterface\n"
      "module m(interface p);\n"
      "  logic r;\n"
      "  initial r = p.s;\n"
      "  initial r = p.t;\n"
      "endmodule\n"
      "module n(interface.mp p);\n"
      "  logic r;\n"
      "  initial r = p.s;\n"
      "  initial r = p.t;\n"
      "endmodule\n"
      "module top; bus i[2](); m u(.p(i[0].mp)); n v(.p(i[1])); endmodule\n",
      f, "top");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "'s' is not accessible through modport 'mp' of interface "
                 "'bus'",
                 {4, 9}, "25.5");
  ExpectNoErrorOn(f.diag.Diagnostics(), {5, 10, 12});
}

TEST(InterfaceModportAgreement, AnElementsOtherModportIsReported) {
  ElabFixture f;
  ElaborateSrc(std::string(kTwoModports) +
                   "module child(bus.a p);\n"
                   "endmodule\n"
                   "module top;\n"
                   "  bus i[2]();\n"
                   "  child c(.p(i[0].b));\n"
                   "  child d(.p(i[0].a));\n"
                   "endmodule\n",
               f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "interface port 'p' selects modport 'a' in the module header but 'b' in "
      "the instance connection; both shall name the same modport",
      10, "25.5"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 11));
}

TEST(InterfaceModportAccess, ANameThatHoldsNoInstanceTakesNoModport) {
  ElabFixture f;
  ElaborateSrc(
      "interface bus; logic d; modport mp(input d); endinterface\n"
      "module m(interface p); endmodule\n"
      "module top;\n"
      "  struct packed {logic mp;} s[2];\n"
      "  bus i[2]();\n"
      "  m u(.p(s[0].mp));\n"
      "  m v(.p(i[0:1]));\n"
      "  m w(.p(i[0].mp));\n"
      "endmodule\n",
      f, "top");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "interface port 'p' must be connected to an interface "
                 "instance or interface port",
                 {6, 7}, "23.3.3.4");
  ExpectNoErrorOn(f.diag.Diagnostics(), {8});
}

TEST(WritersBehindAPortInABlock, AProcedureThatAssignsToANetIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
endinterface
module mid(bus b);
endmodule
module t;
  if (1) begin : g
    bus i();
    mid m(i);
  end
  logic q;
  initial g.m.b.o = q;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "net 'g.m.b.o' cannot be the target of a procedural assignment", 12,
      "10.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
