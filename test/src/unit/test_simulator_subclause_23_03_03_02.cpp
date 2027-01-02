#include <gtest/gtest.h>

#include <cstddef>
#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_designs_printing.h"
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

struct ArrayPortCase {
  std::string_view dim;
  std::string_view held;
  std::string_view change;
  std::string_view printed;
};

constexpr ArrayPortCase kArrayPortCases[] = {
    {"[]", "'{4, 5}", "a = '{6, 7, 8};", "2 5\n3 7\n"},
    {"[$]", "'{4, 5}", "a.push_front(3);", "2 5\n3 4\n"},
    {"[int]", "'{0: 4, 1: 5}", "a[7] = 1; a[1] = 9;", "2 5\n3 9\n"}};

TEST(VariableSizePortSim, AnInputFollowsTheArrayConnectedToIt) {
  for (const ArrayPortCase& each : kArrayPortCases) {
    SCOPED_TRACE(each.dim);
    SimFixture f;
    EXPECT_EQ(
        RunCapture(std::format("module child(input var int a {0});\n"
                               "  initial begin\n"
                               "    #1 $display(\"%0d %0d\", a.size(), a[1]);\n"
                               "    #2 $display(\"%0d %0d\", a.size(), a[1]);\n"
                               "  end\n"
                               "endmodule\n"
                               "module t;\n"
                               "  int a {0} = {1};\n"
                               "  child u(.a(a));\n"
                               "  initial #2 begin {2} end\n"
                               "endmodule\n",
                               each.dim, each.held, each.change),
                   f),
        each.printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VariableSizePortSim, AnOutputDrivesTheArrayConnectedToIt) {
  for (const ArrayPortCase& each : kArrayPortCases) {
    SCOPED_TRACE(each.dim);
    SimFixture f;
    EXPECT_EQ(
        RunCapture(std::format("module child(output int a {0});\n"
                               "  initial begin\n"
                               "    a = {1};\n"
                               "    #2 {2}\n"
                               "  end\n"
                               "endmodule\n"
                               "module t;\n"
                               "  int a {0};\n"
                               "  child u(.a(a));\n"
                               "  initial begin\n"
                               "    #1 $display(\"%0d %0d\", a.size(), a[1]);\n"
                               "    #2 $display(\"%0d %0d\", a.size(), a[1]);\n"
                               "  end\n"
                               "endmodule\n",
                               each.dim, each.held, each.change),
                   f),
        each.printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VariableSizePortSim, ARefIsTheArrayConnectedToIt) {
  for (const ArrayPortCase& each : kArrayPortCases) {
    SCOPED_TRACE(each.dim);
    SimFixture f;
    EXPECT_EQ(
        RunCapture(std::format("module child(ref int a {0});\n"
                               "  initial begin\n"
                               "    #1 $display(\"%0d %0d\", a.size(), a[1]);\n"
                               "    #1 {2}\n"
                               "    #3 $display(\"%0d\", a.size());\n"
                               "  end\n"
                               "endmodule\n"
                               "module t;\n"
                               "  int a {0} = {1};\n"
                               "  child u(.a(a));\n"
                               "  initial begin\n"
                               "    #3 $display(\"%0d %0d\", a.size(), a[1]);\n"
                               "    #1 a.delete();\n"
                               "  end\n"
                               "endmodule\n",
                               each.dim, each.held, each.change),
                   f),
        std::string(each.printed) + "0\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VariableSizePortSim, ARefPairsTheQueuesOfTwoFixedArraysLeftToRight) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module child(ref int p [2][$]);\n"
                 "  initial begin\n"
                 "    #1 p[0].push_back(7);\n"
                 "    #1 $display(\"%0d %0d\", p[0].size(), p[1].size());\n"
                 "  end\n"
                 "endmodule\n"
                 "module t;\n"
                 "  int a [5:4][$];\n"
                 "  child u(.p(a));\n"
                 "  initial begin\n"
                 "    a[4].push_back(1);\n"
                 "    a[4].push_back(2);\n"
                 "    #3 $display(\"%0d %0d %0d\", a[5].size(), a[5][0], "
                 "a[4].size());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 2\n1 7 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VariableSizePortSim, AnInputTakesAnArrayOfAnotherKind) {
  for (std::string_view port : {"[]", "[$]", "[2]"}) {
    for (std::string_view connected : {"[]", "[$]", "[1:0]"}) {
      SCOPED_TRACE(std::format("{} from {}", port, connected));
      SimFixture f;
      EXPECT_EQ(RunCapture(std::format("module child(input var int p {});\n"
                                       "  int n;\n"
                                       "  initial repeat (2) begin\n"
                                       "    #2 n = 0;\n"
                                       "    foreach (p[i]) n = n * 10 + p[i];\n"
                                       "    $display(\"%0d\", n);\n"
                                       "  end\n"
                                       "endmodule\n"
                                       "module t;\n"
                                       "  int a {} = '{{4, 5}};\n"
                                       "  child u(.p(a));\n"
                                       "  initial #3 a = '{{8, 9}};\n"
                                       "endmodule\n",
                                       port, connected),
                           f),
                "45\n89\n");
      EXPECT_FALSE(f.diag.HasErrors());
    }
  }
}

TEST(VariableSizePortSim, EachTypeOfElementCrossesThePort) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct { int n; string s; } rec;\n"
          "module child(input var string s [$], input var real r [],\n"
          "             input var rec e [$], input var int m [$][2],\n"
          "             input var int q [$][$], input var string k [string],\n"
          "             input var int w [2][$]);\n"
          "  initial repeat (2) begin\n"
          "    #2 $display(\"%s %0.1f %0d %s\", s[1], r[0], e[0].n, e[0].s);\n"
          "    $display(\"%0d %0d %s %0d\", m[1][0], q[1][1], k[\"x\"], "
          "w[1][1]);\n"
          "  end\n"
          "endmodule\n"
          "module t;\n"
          "  string s [$] = '{\"ab\", \"the second one\"};\n"
          "  real r [] = '{2.5};\n"
          "  rec e [$];\n"
          "  int m [$][2] = '{'{1, 2}, '{3, 4}};\n"
          "  int q [$][$] = '{'{1}, '{2, 6}};\n"
          "  string k [string] = '{\"x\": \"ten letters\"};\n"
          "  int w [2][$];\n"
          "  child u(.s(s), .r(r), .e(e), .m(m), .q(q), .k(k), .w(w));\n"
          "  initial begin\n"
          "    e.push_back('{6, \"six\"});\n"
          "    w[1] = '{7, 8};\n"
          "    #3 s[1] = \"another string\";\n"
          "    r[0] = 0.5;\n"
          "    e[0] = '{7, \"seven\"};\n"
          "    m[1] = '{5, 5};\n"
          "    q[1].push_front(9);\n"
          "    k[\"x\"] = \"eleven more\";\n"
          "    w[1].push_front(3);\n"
          "  end\n"
          "endmodule\n",
          f),
      "the second one 2.5 6 six\n3 6 ten letters 8\n"
      "another string 0.5 7 seven\n5 2 eleven more 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VariableSizePortSim, AnUnconnectedInputIsEmpty) {
  for (std::string_view connections : {"", ".p(), .a()", ".q()"}) {
    SCOPED_TRACE(connections);
    SimFixture f;
    EXPECT_EQ(
        RunCapture(std::format(
                       "module child(input var int p [], input var int q [$],\n"
                       "             input var int a [string], input var int m "
                       "[2][$]);\n"
                       "  initial #1 $display(\"%0d %0d %0d %0d\", p.size(), "
                       "q.size(), a.size(),\n"
                       "                      m[1].size());\n"
                       "endmodule\n"
                       "module t;\n"
                       "  child u({});\n"
                       "endmodule\n",
                       connections),
                   f),
        "0 0 0 0\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VariableSizePortSim, EachWayOfWritingThePortHoldsItsElements) {
  constexpr std::string_view kShow =
      "  initial #1 $display(\"%0d %0d\", p.size(), p[1]);\n";
  const std::string kLeaf = "module leaf(input var int p [$]);\n" +
                            std::string(kShow) + "endmodule\n";
  struct Way {
    std::string declarations;
    std::string_view instance;
  };
  const Way kWays[] = {
      {kLeaf, "leaf u(.p(a));"},
      {kLeaf, "leaf u(a);"},
      {kLeaf, "if (1) begin : g leaf u(.p(a)); end"},
      {"module child(p);\n  input var int p [$];\n" + std::string(kShow) +
           "endmodule\n",
       "child u(.p(a));"},
      {"module child(.x(p));\n  input var int p [$];\n" + std::string(kShow) +
           "endmodule\n",
       "child u(.x(a));"},
      {"typedef int ints_t [$];\nmodule child(input var ints_t p);\n" +
           std::string(kShow) + "endmodule\n",
       "child u(.p(a));"},
      {kLeaf + "module child(input var int p [$]);\n  leaf l(.p(p));\n"
               "endmodule\n",
       "child u(.p(a));"}};
  for (const Way& way : kWays) {
    SCOPED_TRACE(way.declarations + std::string(way.instance));
    SimFixture f;
    EXPECT_EQ(
        RunCapture(way.declarations + "module t;\n  int a [$] = '{4, 5};\n  " +
                       std::string(way.instance) + "\nendmodule\n",
                   f),
        "2 5\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VariableSizePortSim, AnOutputDrivesAQueueWithinAFixedArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(output int p [$]);\n"
                       "  initial p = '{4, 5};\n"
                       "endmodule\n"
                       "module t;\n"
                       "  int a [2][$];\n"
                       "  child u(.p(a[1]));\n"
                       "  initial #1 $display(\"%0d %0d %0d\", a[0].size(), "
                       "a[1].size(), a[1][1]);\n"
                       "endmodule\n",
                       f),
            "0 2 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedTypePortSim, ARefStringPortIsTheWholeStringItIsConnectedTo) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(ref string p);\n"
                       "  initial begin\n"
                       "    #1 $display(\"in %s %0d\", p, p.len());\n"
                       "    p = \"written by the child\";\n"
                       "    #2 $display(\"in %s %0d\", p, p.len());\n"
                       "    p = \"\";\n"
                       "  end\n"
                       "endmodule\n"
                       "module t;\n"
                       "  string s = \"hello\";\n"
                       "  child u(s);\n"
                       "  initial begin\n"
                       "    #2 $display(\"out %s %0d\", s, s.len());\n"
                       "    s = \"hi\";\n"
                       "    #2 $display(\"out [%s] %0d\", s, s.len());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "in hello 5\n"
            "out written by the child 20\n"
            "in hi 2\n"
            "out [] 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VariableBehindAnExplicitPort, AnOutputIsAssignedInside) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(.w(x), .v(y));
  output x, y;
  logic x, y;
  assign x = 1;
  initial y = 0;
endmodule
module t;
  wire p, q;
  mid m(.w(p), .v(q));
  initial #1 $display("%b %b", p, q);
endmodule
)",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(InoutDeclaredAgain, AsANetIsAccepted) {
  ExpectEachPrints({
      {R"(module mid(x, .w(y));
  inout x, y;
  wire x;
  wire y;
  assign y = x;
endmodule
module t;
  wire a, b;
  assign a = 1;
  mid m(.x(a), .w(b));
  initial #1 $display("%b %b", a, b);
endmodule
)",
       "1 1\n"},
  });
}

TEST(NetOfTheCompilationUnit, TakesSeveralDriversThroughPorts) {
  ExpectEachPrints({
      {R"(wire o;
module m(output wire o);
  assign o = 1;
endmodule
module n(output wire o);
  assign o = 0;
endmodule
module t;
  m u(.o(o));
  n v(.o(o));
  initial #1 $display("%b", o);
endmodule
)",
       "x\n"},
      {R"(wire o;
module m(output wire o);
  assign o = 1;
endmodule
module t;
  m u(.o(o));
  assign o = 0;
  initial #1 $display("%b", o);
endmodule
)",
       "x\n"},
      {R"(wire o;
module t;
  assign o = 1;
  assign o = 0;
  initial #1 $display("%b", o);
endmodule
)",
       "x\n"},
  });
}

TEST(ObjectBehindADrivenHandle, DISABLED_ItsPropertyIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(class C;
  bit x;
endclass
module give(output C h);
  initial h = new;
endmodule
module top;
  C h;
  give d(h);
  initial #1 begin
    h.x = 1;
    $display("%b", h.x);
  end
endmodule
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(InitializedVariableAtAnOutput, AMemberWithNoneIsDriven) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module drive(output bit o);
  assign o = 1'b1;
endmodule
module top;
  typedef struct {bit f; bit g;} st;
  st s;
  drive d(s.f);
  initial #1 $display("%b", s.f);
endmodule
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
