#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <iterator>
#include <string>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_port_connection_elab.h"
#include "helpers_reported_error.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

void ResolveDefaultedPortB(ElabFixture& f, const std::string& connection,
                           const Expr*& b_default,
                           const RtlirPortBinding*& b_binding) {
  auto* design = ElaborateSrc(
      "module child(input logic a, input logic b = 1'b1);\n"
      "endmodule\n"
      "module top;\n"
      "  logic a;\n"
      "  child u0(" +
          connection +
          ");\n"
          "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* inst = &design->top_modules[0]->children[0];
  ASSERT_NE(inst->resolved, nullptr);
  b_default = nullptr;
  for (const auto& port : inst->resolved->ports) {
    if (port.name == "b") b_default = port.default_value;
  }
  ASSERT_NE(b_default, nullptr);
  b_binding = nullptr;
  for (const auto& binding : inst->port_bindings) {
    if (binding.port_name == "b") b_binding = &binding;
  }
  ASSERT_NE(b_binding, nullptr);
}

TEST(WildcardPortConnectionElaboration, WildcardCreatesBindings) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a, output logic b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic a, b;\n"
      "  child u0(.*);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1u);
  const auto& bindings = mod->children[0].port_bindings;
  ASSERT_EQ(bindings.size(), 2u);
  EXPECT_NE(bindings[0].connection, nullptr);
  EXPECT_NE(bindings[1].connection, nullptr);
}

TEST(WildcardPortConnectionElaboration, WildcardBindingHasCorrectDirection) {
  ElabFixture f;
  ExpectTwoPortDirections(f, ".*");
}

TEST(WildcardPortConnectionElaboration, WildcardDoesNotCreateImplicitNet) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a);\n"
      "endmodule\n"
      "module top;\n"
      "  logic a;\n"
      "  child u0(.*);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  for (const auto& net : mod->nets) {
    EXPECT_NE(net.name, "a");
  }
}

TEST(WildcardPortConnectionElaboration, NamedOverrideWithWildcard) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a, input logic b, output logic c);\n"
      "  assign c = a & b;\n"
      "endmodule\n"
      "module top;\n"
      "  logic a, b, c, x;\n"
      "  child u0(.a(x), .*);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1u);
  const auto& bindings = mod->children[0].port_bindings;
  ASSERT_GE(bindings.size(), 3u);
  const RtlirPortBinding* a_binding = nullptr;
  for (const auto& binding : bindings) {
    if (binding.port_name == "a") a_binding = &binding;
  }
  ASSERT_NE(a_binding, nullptr);
  ASSERT_NE(a_binding->connection, nullptr);
  EXPECT_EQ(a_binding->connection->kind, ExprKind::kIdentifier);
  EXPECT_EQ(a_binding->connection->text, "x");
}

TEST(WildcardPortConnectionElaboration, EmptyPortOverrideDisconnectsPort) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic a, output logic b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic a, b;\n"
      "  child u0(.b(), .*);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* inst = &design->top_modules[0]->children[0];
  const RtlirPortBinding* b_binding = nullptr;
  for (const auto& binding : inst->port_bindings) {
    if (binding.port_name == "b") b_binding = &binding;
  }
  ASSERT_NE(b_binding, nullptr);
  EXPECT_EQ(b_binding->connection, nullptr);
}

TEST(WildcardPortConnectionElaboration, EmptyPortOverrideSuppressesDefault) {
  ElabFixture f;
  const Expr* b_default = nullptr;
  const RtlirPortBinding* b_binding = nullptr;
  ResolveDefaultedPortB(f, ".b(), .*", b_default, b_binding);
  EXPECT_NE(b_binding->connection, b_default);
}

TEST(WildcardPortConnectionElaboration, DefaultValueUsedWhenNameNotInScope) {
  ElabFixture f;
  const Expr* b_default = nullptr;
  const RtlirPortBinding* b_binding = nullptr;
  ResolveDefaultedPortB(f, ".*", b_default, b_binding);
  EXPECT_EQ(b_binding->connection, b_default);
}

TEST(WildcardPortConnectionElaboration,
     WildcardDoesNotReferenceWildcardImport) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package pkg;\n"
      "  logic sig;\n"
      "endpackage\n"
      "module child(input logic sig = 1'b1, output logic out);\n"
      "  assign out = sig;\n"
      "endmodule\n"
      "module top;\n"
      "  import pkg::*;\n"
      "  logic out;\n"
      "  child u0(.*);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* inst = &design->top_modules[0]->children[0];
  ASSERT_NE(inst->resolved, nullptr);
  const Expr* sig_default = nullptr;
  for (const auto& port : inst->resolved->ports) {
    if (port.name == "sig") sig_default = port.default_value;
  }
  ASSERT_NE(sig_default, nullptr);
  const RtlirPortBinding* sig_binding = nullptr;
  for (const auto& binding : inst->port_bindings) {
    if (binding.port_name == "sig") sig_binding = &binding;
  }
  ASSERT_NE(sig_binding, nullptr);
  EXPECT_EQ(sig_binding->connection, sig_default);
}

TEST(WildcardPortConnectionElaboration, WildcardBindsInoutPort) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(inout [7:0] bus, output logic [7:0] mon);\n"
      "  assign mon = bus;\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] bus;\n"
      "  logic [7:0] mon;\n"
      "  child u0(.*);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* inst = &design->top_modules[0]->children[0];
  const RtlirPortBinding* bus_binding = nullptr;
  for (const auto& binding : inst->port_bindings) {
    if (binding.port_name == "bus") bus_binding = &binding;
  }
  ASSERT_NE(bus_binding, nullptr);
  EXPECT_EQ(bus_binding->direction, Direction::kInout);
  EXPECT_NE(bus_binding->connection, nullptr);
}

TEST(WildcardPortConnectionElaboration, MixedStylesInSameParent) {
  EXPECT_TRUE(
      ElabOk("module child(input logic a, input logic b);\n"
             "endmodule\n"
             "module top;\n"
             "  logic a, b, c, d;\n"
             "  child u0(a, b);\n"
             "  child u1(.a(c), .b(d));\n"
             "  child u2(.a, .b);\n"
             "  child u3(.*);\n"
             "endmodule\n"));
}

TEST(WildcardPortConnectionElaboration,
     SameWidthButNonEquivalentTypesAreReported) {
  ElabFixture f;
  ElaborateSrc(
      "module leaf(input var shortint p, input var byte q,\n"
      "            input var integer r);\n"
      "endmodule\n"
      "module top;\n"
      "  logic signed [15:0] p;\n"
      "  bit [7:0] q;\n"
      "  logic signed [31:0] r;\n"
      "  leaf l(.*);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'.p' requires equivalent data types", 8,
                            "23.3.2.4"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'.q' requires equivalent data types", 8,
                            "23.3.2.4"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "'.r'", 8, "23.3.2.4"));
}

TEST(WildcardConnectionRules, ADissimilarPairThatWarnsExplicitlyIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "module c(inout wand w);\nendmodule\nmodule t;\n  wor w;\n"
      "  c u(.*);\nendmodule\n",
      f, "t");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.w' between dissimilar net types", 5,
      "23.3.2.4"));
}

struct InternalNet {
  const char* type;
  const char* warns;
};

TEST(WildcardConnectionRules, EachPairThatWarnsExplicitlyAloneIsAnError) {
  const InternalNet kNets[] = {
      {"wire", "........."},    {"wand", "..xxxxx.."},
      {"wor", ".x.xxxx.."},     {"trireg", ".xx...x.."},
      {"tri0", ".xx..xx.."},    {"tri1", ".xx.x.x.."},
      {"uwire", ".xxxxx..."},   {"supply0", "........x"},
      {"supply1", ".......x."},
  };
  for (const InternalNet& internal : kNets) {
    for (std::size_t external = 0; external < std::size(kNets); ++external) {
      ElabFixture f;
      ElaborateSrc(std::string("module c(inout ") + internal.type +
                       " w);\nendmodule\nmodule t;\n  " + kNets[external].type +
                       " w;\n  c u(.*);\nendmodule\n",
                   f, "t");
      EXPECT_EQ(ReportedError(f.diag.Diagnostics(),
                              "implicit .* port connection '.w' between "
                              "dissimilar net types",
                              5, "23.3.2.4"),
                internal.warns[external] == 'x')
          << internal.type << " to " << kNets[external].type;
    }
  }
}

TEST(WildcardConnectionRules, ADissimilarPairThatDoesNotWarnIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module c(inout wand w);\nendmodule\nmodule t;\n  wire w;\n"
      "  c u(.*);\nendmodule\n",
      f, "t");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

bool FindsNoDeclarationOfP(const std::string& src, std::uint32_t line) {
  ElabFixture f;
  ElaborateSrc(src, f, "t");
  return ReportedError(f.diag.Diagnostics(),
                       "implicit .* port connection finds no declaration of "
                       "'p' in the instantiating scope, and the port of "
                       "module 'c' has no default value",
                       line, "23.3.2.4");
}

TEST(WildcardConnectionRules, APortWithNoDefaultAndNoSignalIsAnError) {
  for (const char* port : {"input p", "input var logic p", "input wire [3:0] p",
                           "input var int p", "output p", "output logic p",
                           "output int p", "inout p", "inout wire [3:0] p"}) {
    SCOPED_TRACE(port);
    const std::string kChild = std::string("module c(") + port +
                               ");\nendmodule\nmodule t;\n  logic q;\n";
    EXPECT_TRUE(FindsNoDeclarationOfP(kChild + "  c u(.*);\nendmodule\n", 5));
    EXPECT_TRUE(ElabOk(kChild + "  c u(.*, .p());\nendmodule\n"));
  }
}

TEST(WildcardConnectionRules, AMissingSignalIsReportedInEachPlace) {
  const std::string kInterface = "interface c(input p);\nendinterface\n";
  const std::string kProgram = "program c(input p);\nendprogram\n";
  const std::string kModule = "module c(input p);\nendmodule\n";
  EXPECT_TRUE(FindsNoDeclarationOfP(
      kInterface + "module t;\n  c u(.*);\nendmodule\n", 4));
  EXPECT_TRUE(FindsNoDeclarationOfP(
      kProgram + "module t;\n  c u(.*);\nendmodule\n", 4));
  EXPECT_TRUE(FindsNoDeclarationOfP(kInterface +
                                        "interface i;\n  c u(.*);\n"
                                        "endinterface\nmodule t;\n  i u();\n"
                                        "endmodule\n",
                                    4));
  EXPECT_TRUE(FindsNoDeclarationOfP(
      kModule + "module t;\n  if (1) begin : g\n    c u(.*);\n  end\n"
                "endmodule\n",
      5));
  EXPECT_TRUE(FindsNoDeclarationOfP(
      kModule + "module t;\n  for (genvar i = 0; i < 2; i++)\n    c u(.*);\n"
                "endmodule\n",
      5));
  EXPECT_TRUE(FindsNoDeclarationOfP(
      kModule + "module t;\n  c u[1:0](.*);\nendmodule\n", 4));
}

TEST(WildcardConnectionRules, ANameThatIsNoSignalAheadInTheModuleIsMissing) {
  const std::string kChild = "module c(input p);\nendmodule\n";
  const std::string kPackage = "package k;\n  logic p;\nendpackage\n";
  EXPECT_TRUE(FindsNoDeclarationOfP(
      kChild + "module t;\n  c u(.*);\n  logic p;\nendmodule\n", 4));
  EXPECT_TRUE(FindsNoDeclarationOfP(
      kChild + "logic p;\nmodule t;\n  c u(.*);\nendmodule\n", 5));
  EXPECT_TRUE(FindsNoDeclarationOfP(
      kChild + "module t;\n  logic p;\n  module n;\n    c u(.*);\n"
               "  endmodule\nendmodule\n",
      6));
  EXPECT_TRUE(
      FindsNoDeclarationOfP(kChild + kPackage +
                                "module t;\n  import k::*;\n  c u(.*);\n"
                                "endmodule\n",
                            8));
  EXPECT_TRUE(
      ElabOk(kChild + "module t;\n  logic p;\n  c u(.*);\nendmodule\n"));
  EXPECT_TRUE(ElabOk(kChild + kPackage +
                     "module t;\n  import k::p;\n  c u(.*);\nendmodule\n"));
}

TEST(WildcardConnectionRules, APortThatHasNoNameIsAnError) {
  for (const char* ports : {"d, {a, b}", "d, a[0]", "d, a[1:0]"}) {
    SCOPED_TRACE(ports);
    const std::string kModules = std::string("module c(") + ports +
                                 ");\n  input d;\n  input [1:0] a, b;\n"
                                 "endmodule\nmodule t;\n  logic d;\n";
    ElabFixture f;
    ElaborateSrc(kModules + "  c u(.*);\nendmodule\n", f, "t");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "implicit .* port connection cannot reach port 2 "
                              "of module 'c', which has no name",
                              7, "23.2.2.1"));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
    EXPECT_TRUE(ElabOk(kModules + "  c u(d, );\nendmodule\n"));
  }
  EXPECT_TRUE(
      ElabOk("module c(.p({a, b}), .q(e[0]));\n  input a, b;\n"
             "  input [1:0] e;\nendmodule\nmodule t;\n  wire [1:0] p;\n"
             "  wire q;\n  c u(.*);\nendmodule\n"));
}

TEST(WildcardConnectionRules, MatchingNetsAndVariablesOfEachKindAreAccepted) {
  EXPECT_TRUE(
      ElabOk("module c(inout interconnect n, inout wand w, input wire v,\n"
             "         ref int r);\n"
             "endmodule\n"
             "module top;\n"
             "  wand n;\n"
             "  wand w;\n"
             "  logic v;\n"
             "  int r;\n"
             "  c u(.*);\n"
             "endmodule\n"));
}

TEST(WildcardConnectionRules, AVariableOnTwoOutputPortsIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module c(output logic y);\n"
      "  assign y = 1'b0;\n"
      "endmodule\n"
      "module top;\n"
      "  logic y;\n"
      "  c u1(.*);\n"
      "  c u2(.*);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'y' driven by multiple outputs", 7,
                            "23.3.3.2"));
}

TEST(WildcardConnectionRules, ARefPortWithNoLikeNamedSignalIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "module child(ref logic v);\n"
      "endmodule\n"
      "module top;\n"
      "  child u(.*);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "ref port 'v' of module 'child' cannot be left unconnected",
                    4, "23.3.3.2"));
}

TEST(WildcardConnectionRules,
     StatesOfAStructureUnionOrEnumerationPortComeFromItsWholeType) {
  ExpectPortStatesJudgedByTheWholeType(".*", "23.3.2.4");
}

TEST(WildcardConnectionRules, APortOverAnElementIsJudgedByTheElementsType) {
  ExpectElementPortJudgedByItsType(".*", ".*", "23.3.2.4");
}

TEST(WildcardConnectionRules, ATypeIsNoSignalToConnect) {
  ExpectNoSignalAt(R"(module c_td(input var integer td = 7);
  initial #1 $display("td %0d", td);
endmodule
module c_tp(input var integer tp = 7);
  initial #1 $display("tp %0d", tp);
endmodule
module t #(parameter type tp = integer);
  typedef integer td;
  c_td u_td(.*);
  c_tp u_tp(.*);
endmodule
)",
                   {{9, "td"}, {10, "tp"}});
}

TEST(WildcardConnectionRules,
     WithoutADefaultATypeOrAnInstanceIsNoSignalEither) {
  ExpectNoSignalAt(R"(module c_td(input logic td);
endmodule
module c_ins(input logic ins);
endmodule
module leaf;
endmodule
module t;
  typedef logic td;
  leaf ins ();
  c_td u_td(.*);
  c_ins u_ins(.*);
endmodule
)",
                   {{10, "td"}, {11, "ins"}});
}

TEST(WildcardConnectionRules, ASubroutineAnInstanceOrABlockIsNoSignal) {
  ExpectNoSignalAt(R"(module leaf;
endmodule
module c_fn(input var integer fn = 7);
  initial #1 $display("fn %0d", fn);
endmodule
module c_tk(input var integer tk = 7);
  initial #1 $display("tk %0d", tk);
endmodule
module c_ins(input var integer ins = 7);
  initial #1 $display("ins %0d", ins);
endmodule
module c_gt(input var integer gt = 7);
  initial #1 $display("gt %0d", gt);
endmodule
module c_bl(input var integer bl = 7);
  initial #1 $display("bl %0d", bl);
endmodule
module c_gb(input var integer gb = 7);
  initial #1 $display("gb %0d", gb);
endmodule
module c_gv(input var integer gv = 7);
  initial #1 $display("gv %0d", gv);
endmodule
module t;
  wire w;
  function automatic integer fn();
    return 3;
  endfunction
  task tk();
  endtask
  leaf ins ();
  not gt (w, 1'b0);
  initial begin : bl
  end
  if (1) begin : gb
  end
  genvar gv;
  c_fn u_fn(.*);
  c_tk u_tk(.*);
  c_ins u_ins(.*);
  c_gt u_gt(.*);
  c_bl u_bl(.*);
  c_gb u_gb(.*);
  c_gv u_gv(.*);
endmodule
)",
                   {{38, "fn"},
                    {39, "tk"},
                    {40, "ins"},
                    {41, "gt"},
                    {42, "bl"},
                    {43, "gb"},
                    {44, "gv"}});
}

TEST(WildcardConnectionRules, AnotherDeclarationIsNoSignal) {
  ExpectNoSignalAt(R"(module c_cl(input var integer cl = 7);
  initial #1 $display("cl %0d", cl);
endmodule
module c_cg(input var integer cg = 7);
  initial #1 $display("cg %0d", cg);
endmodule
module c_ck(input var integer ck = 7);
  initial #1 $display("ck %0d", ck);
endmodule
module c_sq(input var integer sq = 7);
  initial #1 $display("sq %0d", sq);
endmodule
module c_pr(input var integer pr = 7);
  initial #1 $display("pr %0d", pr);
endmodule
module c_ch(input var integer ch = 7);
  initial #1 $display("ch %0d", ch);
endmodule
module c_nt(input var integer nt = 7);
  initial #1 $display("nt %0d", nt);
endmodule
module t;
  logic clk;
  class cl;
  endclass
  covergroup cg;
    coverpoint clk;
  endgroup
  clocking ck @(posedge clk);
  endclocking
  sequence sq;
    clk;
  endsequence
  property pr;
    clk;
  endproperty
  checker ch;
  endchecker
  nettype integer nt;
  c_cl u_cl(.*);
  c_cg u_cg(.*);
  c_ck u_ck(.*);
  c_sq u_sq(.*);
  c_pr u_pr(.*);
  c_ch u_ch(.*);
  c_nt u_nt(.*);
endmodule
)",
                   {{40, "cl"},
                    {41, "cg"},
                    {42, "ck"},
                    {43, "sq"},
                    {44, "pr"},
                    {45, "ch"},
                    {46, "nt"}});
}

TEST(WildcardConnectionRules, AnImportedTypeOrFunctionIsNoSignal) {
  ExpectNoSignalAt(R"(package p;
  typedef integer td;
  function automatic integer fn();
    return 3;
  endfunction
endpackage
module c_td(input var integer td = 7);
  initial #1 $display("td %0d", td);
endmodule
module c_fn(input var integer fn = 7);
  initial #1 $display("fn %0d", fn);
endmodule
module t;
  import p::td;
  import p::fn;
  c_td u_td(.*);
  c_fn u_fn(.*);
endmodule
)",
                   {{16, "td"}, {17, "fn"}});
}

TEST(WildcardConnectionRules, ATypeOfABlockHidesTheModulesVariable) {
  ExpectNoSignalAt(R"(module c_n(input var integer n = 7);
  initial #1 $display("n %0d", n);
endmodule
module t;
  integer n = 3;
  if (1) begin : g
    typedef integer n;
    c_n u(.*);
  end
endmodule
)",
                   {{8, "n"}});
}

TEST(WildcardConnectionRules, AFunctionOfABlockHidesTheModulesVariable) {
  ExpectNoSignalAt(R"(module c_n(input var integer n = 7);
  initial #1 $display("n %0d", n);
endmodule
module t;
  integer n = 3;
  if (1) begin : g
    function automatic integer n();
      return 4;
    endfunction
    c_n u(.*);
  end
endmodule
)",
                   {{10, "n"}});
}

TEST(WildcardConnectionRules, ANamedSignedTypeIsNoMatchForAnUnsignedSignal) {
  ElabFixture f;
  ElaborateSrc(R"(typedef int whole;
typedef logic signed [7:0] octet;
module c(input var whole a);
endmodule
module d(input octet b);
endmodule
module t;
  int unsigned a = 3;
  logic [7:0] b = 4;
  c u(.*);
  d v(.b);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.a' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      10, "23.3.2.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.b' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      11, "23.3.2.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(WildcardConnectionRules, APortRefusedAsANetDrawsNoSecondReport) {
  ElabFixture f;
  ElaborateWithPreprocessor(R"(module c(input logic clk, input int n);
endmodule
module d(input logic clk, int n);
endmodule
module e(input wire byte n);
endmodule
module g(input bit [3:0] n);
endmodule
module t;
  logic clk = 0;
  int n = 3;
  c u(.*);
  d v(.clk, .n);
endmodule
module s;
  byte n = 3;
  e u(.*);
  e v(.n);
endmodule
module r;
  bit [3:0] n = 3;
  g u(.*);
endmodule
)",
                            f, "", true);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 1, "6.7.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 3, "6.7.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 5, "6.7.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 5, "6.7.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 7, "6.7.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 5u);
}

TEST(WildcardConnectionRules, ANetRefusedForItsTypeIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(R"(module c(input var int n, input var bit [7:0] k);
endmodule
module t;
  wire int n;
  tri bit [7:0] k;
  c u(.*);
  c v(.n, .k);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 4, "6.7.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 5, "6.7.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(WildcardConnectionRules,
     ASignalOfOtherStatesOrSignThanANetPortIsReported) {
  ElabFixture f;
  ElaborateSrc(
      R"(module c(input wire logic [31:0] n, input wire logic signed [7:0] k);
endmodule
module t;
  bit [31:0] n = 3;
  logic [7:0] k = 3;
  c u(.*);
  c v(.n, .k);
endmodule
)",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      6, "23.3.2.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.k' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      6, "23.3.2.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      7, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.k' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      7, "23.3.2.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(WildcardConnectionRules, ANetTypeBeforeADataTypeIsCompared) {
  ElabFixture f;
  ElaborateSrc(R"(module c(inout wand logic w);
endmodule
module d(inout wire logic w);
endmodule
typedef logic bit4;
module e(inout wand bit4 w);
endmodule
module t;
  wor w;
  c u(.w);
  e v(.*);
  d x(.w);
  c y(.w(w));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.w' between dissimilar net types", 10,
      "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.w' between dissimilar net types", 11,
      "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "port 'w' connected between dissimilar net types",
                              13, "23.3.3.7"));
  EXPECT_EQ(WarningCount(f.diag), 1u);
}

TEST(WildcardConnectionRules, ANetTypeThatADirectiveSetsIsCompared) {
  ElabFixture f;
  ElaborateWithPreprocessor(R"(`default_nettype wand
module c(inout w);
endmodule
module d(input logic w);
endmodule
`default_nettype wire
module e(inout w);
endmodule
module t;
  wor w;
  c u(.w);
  d v(.*);
  e x(.w);
endmodule
)",
                            f, "", true);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.w' between dissimilar net types", 11,
      "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.w' between dissimilar net types", 12,
      "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(WildcardConnectionRules, APortOfTheModuleIsComparedByItsNetType) {
  ElabFixture f;
  ElaborateSrc(R"(module c(inout wand w);
endmodule
module mid(inout wor w);
  c u(.w);
  c v(.*);
  c x(.w(w));
endmodule
module t;
  wor w;
  mid m(w);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.w' between dissimilar net types", 4,
      "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.w' between dissimilar net types", 5,
      "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "port 'w' connected between dissimilar net types",
                              6, "23.3.3.7"));
  EXPECT_EQ(WarningCount(f.diag), 1u);
}

TEST(WildcardConnectionRules, APortOfTheInnerPortsNetTypeIsPassedOn) {
  ElabFixture f;
  ElaborateSrc(R"(module c(inout wand w);
endmodule
module mid(inout wand w);
  c u(.w);
  c v(.*);
endmodule
module low(inout wire w);
  c u(.w);
  c v(.*);
endmodule
module t;
  wand w;
  wire k;
  mid m(w);
  low n(k);
endmodule
)",
               f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(WildcardConnectionRules,
     ANamedPortWithoutAnExpressionNeedsALikeNamedSignal) {
  ElabFixture f;
  ElaborateSrc(
      R"(module m(.p(q), .o()); input q; initial #1 $display("%b", q); endmodule
module t; logic p = 1; m u(.*); endmodule
)",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection finds no declaration of 'o' in the "
      "instantiating scope, and the port of module 'm' has no default value",
      2, "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
