#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_preprocess_and_get.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ImplicitNetSimulation, InterfaceProgramAndStaticCheckerPortsDeclareNets) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface i(input logic a);\n"
                       "endinterface\n"
                       "program p(input logic a);\n"
                       "endprogram\n"
                       "checker c(logic a);\n"
                       "endchecker\n"
                       "module t;\n"
                       "  i ii(n1);\n"
                       "  p pp(n2);\n"
                       "  c cc(n3);\n"
                       "  assign n1 = 1;\n"
                       "  assign n2 = 0;\n"
                       "  initial #1 $display(\"%b %b %b %0d %0d %0d\", n1, "
                       "n2, n3, $bits(n1),\n"
                       "                      $bits(n2), $bits(n3));\n"
                       "endmodule\n",
                       f),
            "1 0 z 1 1 1\n");
}

TEST(ImplicitNetSimulation, InstancePortsInsideAnInterfaceAndAGenerateBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface i(input logic a);\n"
                       "endinterface\n"
                       "interface j;\n"
                       "  i ii(nj);\n"
                       "  assign nj = 1;\n"
                       "endinterface\n"
                       "module t;\n"
                       "  j jj();\n"
                       "  if (1) begin : g\n"
                       "    i ii(ng);\n"
                       "    assign ng = 0;\n"
                       "  end\n"
                       "  initial #1 $display(\"%b %b\", jj.nj, g.ng);\n"
                       "endmodule\n",
                       f),
            "1 0\n");
}

TEST(ImplicitNetSimulation, CompilationUnitNamesAreNoImplicitNets) {
  SimFixture f;
  EXPECT_EQ(RunCapture("wire n;\n"
                       "logic v = 1;\n"
                       "module s(input logic a);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  s u(v);\n"
                       "  assign n = 1;\n"
                       "  initial #1 $display(\"%b %b\", $unit::n, u.a);\n"
                       "endmodule\n",
                       f),
            "1 1\n");
}

TEST(ImplicitNetSimulation, ImportedNamesAreNoImplicitNets) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package k;\n"
                       "  logic x = 1;\n"
                       "  logic y = 1;\n"
                       "  logic p;\n"
                       "  logic q;\n"
                       "endpackage\n"
                       "module s(input logic a);\n"
                       "endmodule\n"
                       "module e;\n"
                       "  import k::x;\n"
                       "  import k::p;\n"
                       "  s u(x);\n"
                       "  assign p = 0;\n"
                       "endmodule\n"
                       "module w;\n"
                       "  import k::*;\n"
                       "  s u(y);\n"
                       "  assign q = 0;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  e ee();\n"
                       "  w ww();\n"
                       "  initial #1 $display(\"%b %b %b %b\", ee.u.a, ww.u.a, "
                       "k::p, k::q);\n"
                       "endmodule\n",
                       f),
            "1 1 0 0\n");
}

TEST(ImplicitNetSimulation, AUnitsParameterIsAnInstancesActual) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(parameter logic [7:0] P = 8'h21;
localparam logic [7:0] L = 8'h43;
module sub #(parameter int I = 1) (input logic [7:0] n);
  initial #I $display("%0d %h", I, n);
endmodule
interface ifc #(parameter int I = 1) (input logic [7:0] n);
  initial #I $display("%0d %h", I, n);
endinterface
program prg #(parameter int I = 1) (input logic [7:0] n);
  initial begin
    #I $display("%0d %h", I, n);
    wait (0);
  end
endprogram
module m;
  sub #(1) a(P);
  sub #(2) b(.n(L));
  if (1) begin : g
    sub #(3) c(L);
  end
  ifc #(4) d(P);
  ifc #(5) e(.n(L));
  prg #(8) f(P);
  prg #(9) h(.n(L));
  initial begin
    #6 $display("%h %0d", P, $bits(P));
    #1 $display("%h %0d", L, $bits(L));
  end
endmodule
)",
                       f),
            "1 21\n2 43\n3 43\n4 21\n5 43\n21 8\n43 8\n8 21\n9 43\n");
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
}

TEST(ImplicitNetSimulation, AUnitsParameterIsAPrimitivesTerminal) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(parameter logic H = 1'b1;
localparam logic Z = 1'b0;
module m;
  wire o, p, q;
  and a(o, H, 1'b1);
  or b(p, Z, 1'b0);
  bufif1 c(q, H, H);
  initial #1 $display("%b %b %b", o, p, q);
  initial #2 $display("%b %b", H, Z);
endmodule
)",
                       f),
            "1 0 1\n1 0\n");
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
}

TEST(ImplicitNetSimulation, AUnitsParameterIsACheckersActual) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(parameter logic [7:0] P = 8'h21;
localparam logic [7:0] L = 8'h43;
checker ck(n, v, event clk);
  assert property (@clk n == v) $display("same"); else $display("other");
endchecker
checker outer(input bit clk);
  ck i(L, 8'h43, posedge clk);
  assert property (@(posedge clk) L == 8'h43) $display("same"); else $display("other");
endchecker
module m;
  bit clk;
  ck a(P, 8'h21, posedge clk);
  outer o(clk);
  initial #1 clk = 1;
  initial #2 $display("%h %h", P, L);
endmodule
)",
                       f),
            "same\nsame\nsame\n21 43\n");
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
}

TEST(ImplicitNetSimulation, AParameterTheUnitDeclaresLaterLeavesTheNet) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module sub #(parameter int I = 1) (input logic n);
  initial #I $display("%0d %b", I, n);
endmodule
module m;
  sub #(1) a(U);
  sub #(2) b(F);
  assign U = 1'b1;
  assign F = 1'b0;
  initial #3 $display("%0d", $bits(U));
endmodule
parameter logic F = 1'b1;
)",
                       f),
            "1 1\n2 0\n1\n");
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
}

constexpr std::string_view kOne =
    "module one(ifc p); initial #1 $display(\"%0d\", p.a); endmodule\n";
constexpr std::string_view kAny =
    "module any(interface p); initial #1 $display(\"%0d\", p.a); endmodule\n";
constexpr std::string_view kTwo =
    "module two(ifc p[2]); initial #1 $display(\"%0d\", p[1].a); endmodule\n";
constexpr std::string_view kUser =
    "interface user(ifc p); initial #1 $display(\"%0d\", p.a); endinterface\n";
constexpr std::string_view kProgram =
    "program prog(ifc p); initial begin #1 $display(\"%0d\", p.a); wait (0); "
    "end endprogram\n";
constexpr std::string_view kData =
    "module data(input d); initial #1 $display(\"%b\", d); endmodule\n";

constexpr std::string_view kNoInterface =
    "interface port 'p' must be connected to an interface instance or "
    "interface port";
constexpr std::string_view kSRedeclared = "redeclaration of 's'";

struct ConnectedDesign {
  std::string_view user;
  std::string_view body;
  std::string_view printed;
};

struct Report {
  uint32_t line;
  std::string_view message;
  std::string_view subclause;
};

struct ReportedDesign {
  std::string_view user;
  std::string_view body;
  std::vector<Report> reports;
};

std::string WithInterface(std::string_view user, std::string_view body) {
  return std::format(
      "interface ifc; int a = 4; modport m(input a); endinterface\n{}{}", user,
      body);
}

void ExpectRuns(const std::vector<ConnectedDesign>& designs) {
  for (const ConnectedDesign& design : designs) {
    SCOPED_TRACE(design.body);
    SimFixture f;
    EXPECT_EQ(RunCapture(WithInterface(design.user, design.body), f),
              design.printed);
    EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  }
}

void ExpectReports(const std::vector<ReportedDesign>& designs) {
  for (const ReportedDesign& design : designs) {
    SCOPED_TRACE(design.body);
    SimFixture f;
    ElaborateSrc(WithInterface(design.user, design.body), f);
    std::string expected;
    for (const Report& report : design.reports) {
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), report.message,
                                report.line, report.subclause));
      expected += std::format("{}: {}\n", report.line, report.message);
    }
    EXPECT_EQ(ErrorsOf(f.diag.Diagnostics()), expected);
  }
}

TEST(InterfaceDeclarationOrderRun, AnInstanceAboveItsUserIsConnected) {
  ExpectRuns({
      {kOne, "module t;\n  ifc s();\n  one u(s);\nendmodule\n", "4\n"},
      {kOne, "module t;\n  ifc s();\n  one u(.p(s));\nendmodule\n", "4\n"},
      {kAny, "module t;\n  ifc s();\n  any u(.p(s));\nendmodule\n", "4\n"},
      {kTwo, "module t;\n  ifc s[2]();\n  two u(s);\nendmodule\n", "4\n"},
      {kOne, "module t;\n  ifc s[2]();\n  one u(s[1]);\nendmodule\n", "4\n"},
      {kUser,
       "interface holder;\n  ifc s();\n  user u(s);\nendinterface\n"
       "module t;\n  holder h();\nendmodule\n",
       "4\n"},
      {kProgram, "module t;\n  ifc s();\n  prog u(s);\nendmodule\n", "4\n"},
  });
}

TEST(InterfaceDeclarationOrderRun, AnInstanceBelowItsUserIsReported) {
  const std::vector<Report> kBoth = {{4, kNoInterface, "23.3.3.4"},
                                     {5, kSRedeclared, "23.9"}};
  ExpectReports({
      {kOne, "module t;\n  one u(s);\n  ifc s();\nendmodule\n", kBoth},
      {kOne, "module t;\n  one u(.p(s));\n  ifc s();\nendmodule\n", kBoth},
      {kAny, "module t;\n  any u(.p(s));\n  ifc s();\nendmodule\n", kBoth},
      {kTwo, "module t;\n  two u(s);\n  ifc s[2]();\nendmodule\n", kBoth},
      {kUser,
       "interface holder;\n  user u(s);\n  ifc s();\nendinterface\n"
       "module t;\n  holder h();\nendmodule\n",
       kBoth},
      {kProgram, "module t;\n  prog u(s);\n  ifc s();\nendmodule\n", kBoth},
      {kOne,
       "module t;\n  ifc r();\n  one a(r);\n  one u(s);\n  ifc s();\n"
       "  one b(r);\nendmodule\n",
       {{6, kNoInterface, "23.3.3.4"}, {7, kSRedeclared, "23.9"}}},
  });
}

TEST(InterfaceDeclarationOrderRun, AGenerateBlocksInstanceAboveIsConnected) {
  ExpectRuns({
      {kOne,
       "module t;\n  if (1) begin : g\n    ifc s();\n    one u(s);\n  end\n"
       "endmodule\n",
       "4\n"},
      {kOne,
       "module t;\n  case (1)\n    1: begin : g\n      ifc s();\n"
       "      one u(s);\n    end\n  endcase\nendmodule\n",
       "4\n"},
      {kOne,
       "module t;\n  if (1) begin : g\n    ifc s();\n"
       "    if (1) begin : h\n      one u(s);\n    end\n  end\nendmodule\n",
       "4\n"},
      {kOne,
       "module t;\n  ifc s();\n  if (1) begin : g\n    one u(s);\n  end\n"
       "endmodule\n",
       "4\n"},
  });
}

TEST(InterfaceDeclarationOrderRun, AGenerateBlocksInstanceBelowIsReported) {
  const std::vector<Report> kBoth = {{5, kNoInterface, "23.3.3.4"},
                                     {6, kSRedeclared, "23.9"}};
  ExpectReports({
      {kOne,
       "module t;\n  if (1) begin : g\n    one u(s);\n    ifc s();\n  end\n"
       "endmodule\n",
       kBoth},
      {kOne,
       "module t;\n  if (1) begin\n    one u(s);\n    ifc s();\n  end\n"
       "endmodule\n",
       kBoth},
      {kOne,
       "module t;\n  for (genvar i = 0; i < 1; i++) begin : g\n    one u(s);\n"
       "    ifc s();\n  end\nendmodule\n",
       kBoth},
      {kOne,
       "module t;\n  case (1)\n    1: begin : g\n      one u(s);\n"
       "      ifc s();\n    end\n  endcase\nendmodule\n",
       {{6, kNoInterface, "23.3.3.4"}, {7, kSRedeclared, "23.9"}}},
  });
}

TEST(InterfaceDeclarationOrderRun, AScopeAboveTheOutersInstanceIsReported) {
  ExpectReports({
      {kOne,
       "module t;\n  if (1) begin : g\n    one u(s);\n  end\n  ifc s();\n"
       "endmodule\n",
       {{5, kNoInterface, "23.3.3.4"}}},
      {kOne,
       "module t;\n  if (1) begin : g\n    if (1) begin : h\n"
       "      one u(s);\n    end\n    ifc s();\n  end\nendmodule\n",
       {{6, kNoInterface, "23.3.3.4"}}},
      {kOne,
       "module t;\n  module n;\n    one u(s);\n  endmodule\n  n i();\n"
       "  ifc s();\nendmodule\n",
       {{5, kNoInterface, "23.3.3.4"}}},
  });
}

TEST(InterfaceDeclarationOrderRun, ABlockTakesTheOuterInstanceAboveItsOwn) {
  ExpectRuns({{kOne,
               "module t;\n  ifc s();\n  initial s.a = 7;\n"
               "  if (1) begin : g\n    one u(s);\n    ifc s();\n  end\n"
               "endmodule\n",
               "7\n"}});
}

TEST(InterfaceDeclarationOrderRun, AnImplicitConnectionTakesAnInstanceAbove) {
  ExpectRuns({
      {kOne, "module t;\n  ifc p();\n  one u(.p);\nendmodule\n", "4\n"},
      {kOne, "module t;\n  ifc p();\n  one u(.*);\nendmodule\n", "4\n"},
  });
}

TEST(InterfaceDeclarationOrderRun, AnImplicitConnectionToOneBelowIsReported) {
  ExpectReports({
      {kOne,
       "module t;\n  one u(.p);\n  ifc p();\nendmodule\n",
       {{4,
         "implicit named port connection '.p' requires signal 'p' to be "
         "declared in the instantiating scope",
         "23.3.2.3"},
        {4, kNoInterface, "23.3.3.4"}}},
      {kOne,
       "module t;\n  one u(.*);\n  ifc p();\nendmodule\n",
       {{4, "interface port 'p' of module 'one' cannot be left unconnected",
         "23.3.3.4"}}},
  });
}

TEST(InterfaceDeclarationOrderRun, AHierarchicalNameReachesAnInstanceBelow) {
  ExpectRuns({
      {kOne, "module t;\n  one u(s.m);\n  ifc s();\nendmodule\n", "4\n"},
      {kOne, "module t;\n  one u(e[1].m);\n  ifc e[2]();\nendmodule\n", "4\n"},
  });
}

TEST(InterfaceDeclarationOrderRun, WithNoDefaultNettypeTheNetIsReported) {
  SimFixture f;
  PreprocessAndCapture(
      "`default_nettype none\n" + WithInterface(kOne,
                                                "module t;\n  one u(s);\n"
                                                "  ifc s();\nendmodule\n"),
      f);
  const DiagnosticView kReported = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(kReported,
                            "implicit net 's' forbidden by `default_nettype "
                            "none",
                            5, "22.8"));
  EXPECT_TRUE(ReportedError(kReported, kNoInterface, 5, "23.3.3.4"));
  EXPECT_FALSE(ErrorOnLine(kReported, 6));
}

TEST(InterfaceDeclarationOrderRun, ABoundInstanceStandsBelowEveryUser) {
  ExpectReports(
      {{kOne,
        "module t;\n  one u(s);\nendmodule\nbind t ifc s();\n",
        {{4, kNoInterface, "23.3.3.4"},
         {6,
          "bind instance name 's' clashes with existing name in target scope "
          "'t'",
          "23.11"}}}});
}

TEST(InterfaceDeclarationOrderRun, ADataPortAboveTheInstanceTakesANet) {
  ExpectReports({{kData,
                  "module t;\n  data u(s);\n  ifc s();\nendmodule\n",
                  {{5, kSRedeclared, "23.9"}}}});
  ExpectRuns({{kData,
               "module t;\n  module n;\n    data u(s);\n    assign s = 1;\n"
               "  endmodule\n  n i();\n  ifc s();\nendmodule\n",
               "1\n"}});
}

TEST(InterfaceDeclarationOrderRun, AnElementOfAnUndeclaredNameIsReported) {
  SimFixture f;
  ElaborateSrc(WithInterface(kOne, "module t;\n  one u(s[1]);\nendmodule\n"),
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoInterface, 4, "23.3.3.4"));
}

TEST(InterfaceDeclarationOrderRun,
     DISABLED_AnElementOfAnArrayBelowItsUserIsANet) {
  SimFixture f;
  ElaborateSrc(
      WithInterface(kOne,
                    "module t;\n  one u(s[1]);\n  ifc s[2]();\nendmodule\n"),
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kSRedeclared, 5, "23.9"));
}

constexpr std::string_view kRRedeclared = "redeclaration of 'r'";
constexpr std::string_view kScalarSelect =
    "bit-select or part-select of a scalar is illegal";

void ElaborateConnection(std::string_view actual, std::string_view below,
                         SimFixture& f) {
  ElaborateSrc(std::format("module q(input a);\nendmodule\n"
                           "module t;\n  q u({});\n{}endmodule\n",
                           actual, below),
               f);
}

TEST(ConnectionAboveADeclaration, ANetDeclaredBelowIsARedeclaration) {
  SimFixture f;
  ElaborateConnection("r", "  wire r;\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kRRedeclared, 5, "6.5"));
}

TEST(ConnectionAboveADeclaration, AnOperatorOnAnUndeclaredNameIsAccepted) {
  SimFixture f;
  ElaborateConnection("~r", "", f);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
}

TEST(ConnectionAboveADeclaration,
     DISABLED_ANetBelowItsUseUnderAnOperatorIsARedeclaration) {
  SimFixture f;
  ElaborateConnection("~r", "  wire r;\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kRRedeclared, 5, "6.5"));
}

TEST(ConnectionAboveADeclaration,
     DISABLED_ASelectOfAnUndeclaredNameIsReported) {
  SimFixture f;
  ElaborateConnection("r[0]", "", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kScalarSelect, 4, "11.5.1"));
}

TEST(ConnectionAboveADeclaration,
     DISABLED_ASelectOfAVectorBelowIsReportedWithTheVector) {
  SimFixture f;
  ElaborateConnection("r[1]", "  wire [1:0] r;\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kScalarSelect, 4, "11.5.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kRRedeclared, 5, "6.5"));
}

TEST(ImplicitNetSimulation, AnUndrivenImplicitNetReadsHighImpedance) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module m(input logic x);
endmodule
module t;
  m u(.x(nosuch));
  m v(.x(~nosuch));
  initial #1 $display("x=%b y=%b", u.x, v.x);
endmodule
)",
                       f),
            "x=z y=x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitNetSimulation, DISABLED_ALetIsAnActualAndNoImplicitNet) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module probe (input var int a);
  initial #1 $display("%0d", a);
endmodule
module cpu;
  let half = 8'h21;
  probe p (.a(half));
endmodule
)",
                       f),
            "33\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitNetSimulation, ANameABlockImportsIsAnImplicitNetOutsideIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package pk;
  logic s = 1;
endpackage
module probe (input wire a);
endmodule
module m;
  if (1) begin : g
    import pk::s;
    probe q (.a(s));
  end
  probe p (.a(s));
  initial #1 $display("%b %b", p.a, g.q.a);
endmodule
)",
                       f),
            "z 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitNetSimulation, ANameOneBlockImportsIsAnImplicitNetOfAnotherBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package k; wire w; logic b; endpackage
module child(input logic a); endmodule
module t;
  import k::w;
  if (1) begin : g
    import k::b;
    child u(b);
  end
  if (1) begin : h
    child u(b);
  end
  child u(w);
  initial #1 $display("%b", h.b);
endmodule
)",
                       f),
            "z\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitNetSimulation, DISABLED_AnUndeclaredNameUnderAnOrIsAnUndrivenNet) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          R"(module m(input wire x); initial #1 $display("x=%b", x); endmodule
module t; m u(.x(nosuch | 1'b0)); endmodule
)",
          f),
      "x=x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitNetSimulation,
     DISABLED_AnUndeclaredNameUnderANegationIsAnUndrivenNet) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          R"(module m(input wire x); initial #1 $display("x=%b", x); endmodule
module t; m u(.x(~nosuch)); endmodule
)",
          f),
      "x=x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
