#include <gtest/gtest.h>

#include <cstddef>
#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(PortConnectionRulesForVariablesSimulation,
     InputPortReceivesValueFromParent) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] drv = 8'h42;\n"
      "  logic [7:0] result;\n"
      "  child u(.a(drv), .b(result));\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x42u);
}

TEST(PortConnectionRulesForVariablesSimulation,
     OutputPortDrivesParentVariable) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(output logic [7:0] y);\n"
      "  initial y = 8'h55;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] result;\n"
      "  child u(.y(result));\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x55u);
}

TEST(PortConnectionRulesForVariablesSimulation,
     UnconnectedInputVarTakesDataTypeDefault) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input var logic [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] result;\n"
      "  child u(.b(result));\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "xxxxxxxx");
}

TEST(PortConnectionRulesForVariablesSimulation, RefPortWriteReflectsInParent) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(ref logic [7:0] v);\n"
      "  initial v = 8'hAB;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] shared;\n"
      "  child u(shared);\n"
      "endmodule\n",
      f, "shared");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
}

TEST(PortConnectionRulesForVariablesSimulation,
     VariableInputPortReceivesLiteral) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input var logic [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] result;\n"
      "  child u(.a(8'd7), .b(result));\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 7u);
}

TEST(PortConnectionRulesForVariablesSimulation,
     VariableInputPortReceivesNetPositional) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input var logic [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] w;\n"
      "  assign w = 8'h33;\n"
      "  logic [7:0] result;\n"
      "  child u(w, result);\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x33u);
}

TEST(PortConnectionRulesForVariablesSimulation,
     UnconnectedFourStateInputVarDefaultsToX) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input var logic [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] result;\n"
      "  child u(.b(result));\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "xxxxxxxx");
}

TEST(PortConnectionRulesForVariablesSimulation,
     UnconnectedTwoStateInputVarDefaultsToZero) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input var bit [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] result;\n"
      "  child u(.b(result));\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "00000000");
}

TEST(RefPortSimulation, WritesOnEitherSideAreSeenOnTheOther) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(ref int r);\n"
                       "  initial begin\n"
                       "    #1 $display(\"child %0d\", r);\n"
                       "    #2 $display(\"child2 %0d\", r);\n"
                       "    r = r + 11;\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  int v = 10;\n"
                       "  child c(.r(v));\n"
                       "  initial begin\n"
                       "    #2 v = 20;\n"
                       "    $display(\"parent %0d\", v);\n"
                       "    #2 $display(\"final %0d\", v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "child 10\nparent 20\nchild2 20\nfinal 31\n");
}

TEST(RefPortSimulation, RefPortBesideTheOtherDirections) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(input logic [7:0] a, b, output logic "
                       "[7:0] s, inout wire io, ref int r);\n"
                       "  assign s = a + b;\n"
                       "  assign io = 1'b1;\n"
                       "  initial #1 r = 42;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic [7:0] s;\n"
                       "  wire io;\n"
                       "  int r = 0;\n"
                       "  child c(.a(8'd5), .b(8'd7), .s(s), .io(io), .r(r));\n"
                       "  initial #2 $display(\"sum %0d r %0d io %0d\", s, r, "
                       "io);\n"
                       "endmodule\n",
                       f),
            "sum 12 r 42 io 1\n");
}

TEST(GenerateBlockRefConnectionSim, ARefReachesTheVariableItsBlockDeclares) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(ref logic [7:0] r);\n"
                       "  initial #1 r = 8'h5A;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  if (1) begin : g\n"
                       "    logic [7:0] v = 8'h00;\n"
                       "    child c(.r(v));\n"
                       "  end\n"
                       "  initial #2 $display(\"g.v %h\", g.v);\n"
                       "endmodule\n",
                       f),
            "g.v 5a\n");
}

TEST(GenerateBlockRefConnectionSim, TheBlocksVariableStandsOverTheModules) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(ref logic [7:0] r);\n"
                       "  initial #1 r = 8'h5A;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic [7:0] v = 8'hC3;\n"
                       "  if (1) begin : g\n"
                       "    logic [7:0] v = 8'h00;\n"
                       "    child c(.r(v));\n"
                       "  end\n"
                       "  initial #2 $display(\"g.v %h v %h\", g.v, v);\n"
                       "endmodule\n",
                       f),
            "g.v 5a v c3\n");
}

constexpr std::string_view kNamedTypes =
    "typedef real rt; typedef shortreal rs; typedef realtime rm;\n"
    "typedef rt r2; typedef string st; typedef int it;\n"
    "typedef logic [3:0] lt; typedef struct packed {logic [3:0] a;} ps;\n"
    "typedef struct packed {bit [3:0] a;} p2;\n"
    "typedef enum {C, D} e2; typedef enum logic [1:0] {E, F} e4;\n"
    "package pk;\n"
    "  typedef real rp; typedef logic [3:0] lp; typedef enum {G, H} eg;\n"
    "endpackage\n"
    "nettype real nr; nettype shortreal ns; nettype rt nt; nettype nr n2;\n"
    "function automatic real sum(input real d[]);\n"
    "  sum = 0.0;\n"
    "  foreach (d[i]) sum += d[i];\n"
    "endfunction\n"
    "nettype real nsum with sum;\n";

std::string OfTypeName(std::string_view design, std::string_view type) {
  std::string out(design);
  for (std::size_t at = out.find("TYPE"); at != std::string::npos;
       at = out.find("TYPE", at + type.size())) {
    out.replace(at, 4, type);
  }
  return out;
}

std::string OfType(std::string_view design, std::string_view type) {
  return std::string(kNamedTypes) + OfTypeName(design, type);
}

TEST(NamedTypePortSim, ARealValueCrossesAPortOfEveryRealType) {
  for (std::string_view type :
       {"real", "shortreal", "realtime", "rt", "rs", "rm", "r2", "pk::rp"}) {
    SCOPED_TRACE(type);
    SimFixture f;
    EXPECT_EQ(
        RunCapture(
            OfType("module d(output TYPE p, output TYPE q, input var TYPE i,\n"
                   "         ref TYPE r, output TYPE a [2]);\n"
                   "  initial begin\n"
                   "    p = 1.5; r = 3.25; a[0] = 0.5; a[1] = 4.75;\n"
                   "  end\n"
                   "  assign q = 2.25;\n"
                   "  initial #1 $display(\"%0.2f %0.2f %0.2f %0.2f\",\n"
                   "                      p, q, i, a[1]);\n"
                   "  initial #3 $display(\"%0.2f\", i);\n"
                   "endmodule\n"
                   "module n(b);\n"
                   "  output TYPE b;\n"
                   "  initial b = 6.5;\n"
                   "endmodule\n"
                   "module t;\n"
                   "  real p, q, i = 5.25, b;\n"
                   "  TYPE r;\n"
                   "  TYPE a [2];\n"
                   "  d u(p, q, i, r, a);\n"
                   "  n v(b);\n"
                   "  initial #2 begin\n"
                   "    $display(\"%0.2f %0.2f %0.2f %0.2f %0.2f %0.2f\",\n"
                   "             p, q, r, a[0], a[1], b);\n"
                   "    i = 7.75;\n"
                   "  end\n"
                   "endmodule\n",
                   type),
            f),
        "1.50 2.25 5.25 4.75\n1.50 2.25 3.25 0.50 4.75 6.50\n7.75\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(NamedTypePortSim, ARealValueCrossesAPortOfATypeParameter) {
  SimFixture f;
  EXPECT_EQ(RunCapture(OfType("module d #(type P = TYPE) (output P p);\n"
                              "  initial p = 1.5;\n"
                              "endmodule\n"
                              "module t;\n"
                              "  real v, w;\n"
                              "  d u(v);\n"
                              "  d #(real) x(w);\n"
                              "  initial #1 $display(\"%0.2f %0.2f\", v, w);\n"
                              "endmodule\n",
                              "rt"),
                       f),
            "1.50 1.50\n");
}

TEST(NamedTypePortSim, ARealNettypesValueCrossesItsPorts) {
  for (std::string_view type : {"nr", "ns", "nt", "n2", "nsum"}) {
    SCOPED_TRACE(type);
    SimFixture f;
    EXPECT_EQ(RunCapture(OfType("module o(output TYPE p);\n"
                                "  assign p = 1.5;\n"
                                "  initial #1 $display(\"out %0.2f\", p);\n"
                                "endmodule\n"
                                "module i(input TYPE p);\n"
                                "  initial #2 $display(\"in %0.2f\", p);\n"
                                "endmodule\n"
                                "module b(p);\n"
                                "  inout TYPE p;\n"
                                "  initial #3 $display(\"inout %0.2f\", p);\n"
                                "endmodule\n"
                                "module t;\n"
                                "  TYPE w;\n"
                                "  o u(w);\n"
                                "  i v(w);\n"
                                "  b x(w);\n"
                                "  initial #4 $display(\"net %0.2f\", w);\n"
                                "endmodule\n",
                                type),
                         f),
              "out 1.50\nin 1.50\ninout 1.50\nnet 1.50\n");
  }
}

TEST(NamedTypePortSim, ARealNettypesPortsAreResolvedTogether) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(OfType("module o #(parameter real V = 1.5) (output TYPE p);\n"
                        "  assign p = V;\n"
                        "endmodule\n"
                        "module b(inout TYPE p);\n"
                        "  assign p = 0.25;\n"
                        "  initial #1 $display(\"inout %0.2f\", p);\n"
                        "endmodule\n"
                        "module t;\n"
                        "  TYPE w;\n"
                        "  o u(w);\n"
                        "  o #(2.25) v(w);\n"
                        "  b x(w);\n"
                        "  initial #2 $display(\"net %0.2f\", w);\n"
                        "endmodule\n",
                        "nsum"),
                 f),
      "inout 4.00\nnet 4.00\n");
}

TEST(NamedTypePortSim, AnUnassignedPortHoldsItsTypesDefault) {
  struct Default {
    std::string_view type;
    std::string_view value;
  };
  for (const Default& each :
       {Default{"logic [3:0]", "xxxx"}, Default{"lt", "xxxx"},
        Default{"pk::lp", "xxxx"}, Default{"ps", "xxxx"}, Default{"e4", "xx"},
        Default{"bit [3:0]", "0000"}, Default{"p2", "0000"},
        Default{"it", "00000000000000000000000000000000"}}) {
    SCOPED_TRACE(each.type);
    SimFixture f;
    EXPECT_EQ(RunCapture(OfType("module d(output TYPE p, input var TYPE i);\n"
                                "  initial #1 $display(\"%b %b\", p, i);\n"
                                "endmodule\n"
                                "module t;\n"
                                "  d u();\n"
                                "endmodule\n",
                                each.type),
                         f),
              std::format("{0} {0}\n", each.value));
  }
}

TEST(NamedTypePortSim, AStringPortHoldsItsString) {
  for (std::string_view type : {"string", "st"}) {
    SCOPED_TRACE(type);
    SimFixture f;
    EXPECT_EQ(
        RunCapture(OfType("module d(input var TYPE i, output TYPE p,\n"
                          "         output TYPE q);\n"
                          "  initial begin\n"
                          "    p = \"hello\";\n"
                          "    #1 $display(\"%s %0d %s %0d [%s] %0d\", i,\n"
                          "                i.len(), p, p.len(), q,\n"
                          "                q.len());\n"
                          "  end\n"
                          "endmodule\n"
                          "module t;\n"
                          "  string s = \"abc\";\n"
                          "  d u(s, , );\n"
                          "endmodule\n",
                          type),
                   f),
        "abc 3 hello 5 [] 0\n");
  }
}

TEST(NamedTypePortSim, AnEnumerationPortNamesItsMember) {
  struct Member {
    std::string_view type;
    std::string_view name;
    std::string_view printed;
  };
  for (const Member& each : {Member{"e2", "D", "D"}, Member{"e4", "F", "F"},
                             Member{"pk::eg", "pk::H", "H"}}) {
    SCOPED_TRACE(each.type);
    SimFixture f;
    const std::string kDesign = std::format(
        "module d(input var TYPE i, output TYPE p);\n"
        "  initial begin\n"
        "    p = {0};\n"
        "    #1 $display(\"%s %s\", i.name(), p.name());\n"
        "  end\n"
        "endmodule\n"
        "module t;\n"
        "  TYPE v = {0};\n"
        "  d u(v, );\n"
        "endmodule\n",
        each.name);
    EXPECT_EQ(RunCapture(OfType(kDesign, each.type), f),
              std::format("{0} {0}\n", each.printed));
  }
}

TEST(NamedTypePortSim, AnEnumerationReachesAPortThroughATypeParameter) {
  for (std::string_view instance :
       {"typedef enum {E, F, G} e_t;\n  e_t v = F;\n  d #(.T(e_t)) u(v, );",
        "typedef enum {E, F, G} e_t;\n  typedef e_t f_t;\n  f_t v = F;\n"
        "  d #(f_t) u(v, );",
        "pk::e_t v = pk::F;\n  d #(.T(pk::e_t)) u(v, );"}) {
    SCOPED_TRACE(instance);
    SimFixture f;
    EXPECT_EQ(RunCapture("package pk; typedef enum {E, F, G} e_t; endpackage\n"
                         "module d #(parameter type T = int)\n"
                         "    (input var T i, output T p);\n"
                         "  initial begin\n    p = p.last();\n"
                         "    #1 $display(\"%s %s %0d\", i.name(), p.name(),\n"
                         "                p.num());\n  end\nendmodule\n"
                         "module t;\n  " +
                             std::string(instance) + "\nendmodule\n",
                         f),
              "F G 3\n");
    EXPECT_FALSE(f.has_errors);
  }
}

constexpr std::string_view kArrayTypes =
    "typedef logic [3:0] a2 [2]; typedef a2 n2;\n"
    "package pk; typedef logic [3:0] a3 [2]; endpackage\n";

TEST(ArrayTypedefPortSim, HasTheTypedefsDimensions) {
  for (std::string_view type : {"a2", "n2", "pk::a3"}) {
    for (std::string_view direction :
         {"input", "output", "input var", "inout"}) {
      const std::string kPort =
          std::string(direction) + " " + std::string(type) + " p";
      for (const std::string& unit :
           {"module d(" + kPort + ");\n", "module d(p);\n  " + kPort + ";\n"}) {
        SCOPED_TRACE(unit);
        SimFixture f;
        EXPECT_EQ(RunCapture(std::string(kArrayTypes) + unit +
                                 "  initial #1 $display(\"%0d %0d\",\n"
                                 "                      $bits(p), $size(p));\n"
                                 "endmodule\n"
                                 "module t;\n"
                                 "  wire [3:0] x [2];\n  d u(x);\n"
                                 "endmodule\n",
                             f),
                  "8 2\n");
        EXPECT_FALSE(f.diag.HasErrors());
      }
    }
  }
}

TEST(ArrayTypedefPortSim, EachElementCrossesThePort) {
  for (std::string_view type : {"a2", "n2", "pk::a3"}) {
    SCOPED_TRACE(type);
    SimFixture f;
    EXPECT_EQ(RunCapture(
                  std::string(kArrayTypes) +
                      OfTypeName(
                          "module o(output TYPE p);\n"
                          "  initial begin p[0] = 7; p[1] = 9; end\n"
                          "endmodule\n"
                          "module w(output TYPE p);\n"
                          "  initial p = '{3, 4};\nendmodule\n"
                          "module i(input TYPE p);\n"
                          "  initial #1 $display(\"%0d %0d\", p[0], p[1]);\n"
                          "endmodule\n"
                          "module r(ref TYPE p);\n"
                          "  initial p[1] = 9;\nendmodule\n"
                          "module t;\n"
                          "  logic [3:0] x [2], y [2];\n"
                          "  logic [3:0] z [2] = '{5, 6};\n"
                          "  logic [3:0] v [2] = '{1, 2};\n"
                          "  o a(x); w b(y); i c(z); r e(v);\n"
                          "  initial #2 $display(\"%0d %0d %0d %0d %0d %0d\",\n"
                          "      x[0], x[1], y[0], y[1], v[0], v[1]);\n"
                          "endmodule\n",
                          type),
                  f),
              "5 6\n7 9 3 4 1 9\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(NamedTypePortSim, AStringPortCarriesEachValueWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module src(output string p, output string q);\n"
          "  initial begin\n"
          "    p = \"hello\";\n"
          "    #2 p = \"hi\";\n"
          "    #2 p = \"\";\n"
          "    #2 p = \"hello again\";\n"
          "  end\n"
          "  assign q = {p, \"?\"};\n"
          "endmodule\n"
          "module mid(output string p, output string q);\n"
          "  src u(p, q);\n"
          "endmodule\n"
          "interface ifc(input var string s); endinterface\n"
          "module snk(input var string i, input var string j,\n"
          "           input var string k);\n"
          "  int n = 0;\n"
          "  always @(i) n++;\n"
          "endmodule\n"
          "program prg(input var string s);\n"
          "  initial #9 $display(\"%s %0d\", s, s.len());\n"
          "endprogram\n"
          "module t;\n"
          "  string p, q, s;\n"
          "  mid m(.*);\n"
          "  snk r(p, {s, \"-\"}, \"literal\");\n"
          "  ifc w(.s(p));\n"
          "  prg z(.s(p));\n"
          "  initial begin\n"
          "    s = \"aaa\";\n"
          "    #2 s = \"bb\";\n"
          "    #2 s = \"\";\n"
          "    #2 s = \"cccc\";\n"
          "  end\n"
          "  initial\n"
          "    repeat (4) begin\n"
          "      #1 $display(\"%s|%s|%0d|%s|%s|%s|%s\", p, q, p.len(), r.i,\n"
          "                  r.j, r.k, w.s);\n"
          "      #1;\n"
          "    end\n"
          "  initial #8 $display(\"%0d\", r.n >= 3);\n"
          "endmodule\n",
          f),
      "hello|hello?|5|hello|aaa-|literal|hello\n"
      "hi|hi?|2|hi|bb-|literal|hi\n"
      "|?|0||-|literal|\n"
      "hello again|hello again?|11|hello again|cccc-|literal|hello again\n"
      "1\n"
      "hello again 11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
