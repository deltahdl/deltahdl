#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(NonAnsiPortExpressionSimulation, SplitPortsFillHalvesOfTheVector) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module split_ports(a[7:4], a[3:0]);\n"
                       "  input [7:0] a;\n"
                       "  initial #1 $display(\"hi %0d lo %0d a %0d\", a[7:4], "
                       "a[3:0], a);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  split_ports s(4'd10, 4'd5);\n"
                       "endmodule\n",
                       f),
            "hi 10 lo 5 a 165\n");
}

TEST(NonAnsiPortExpressionSimulation, SplitOutputPortsCarryHalvesOut) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sp(y[7:4], y[3:0]);\n"
                       "  output [7:0] y;\n"
                       "  assign y = 8'hC3;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  wire [3:0] h, l;\n"
                       "  sp s(h, l);\n"
                       "  initial #1 $display(\"h %h l %h y %h\", h, l, s.y);\n"
                       "endmodule\n",
                       f),
            "h c l 3 y c3\n");
}

TEST(NonAnsiPortExpressionSimulation, ExplicitPortsReachConcatAndBitSelect) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module renamed_concat(.a({b, c}), f, .g(h[1]));\n"
                       "  input b, c;\n"
                       "  output [3:0] f;\n"
                       "  output [1:0] h;\n"
                       "  assign f = 4'd9;\n"
                       "  assign h = 2'b11;\n"
                       "  initial #1 $display(\"a %0d f %0d g %0d\", {b, c} + "
                       "3'd2, f, top.pg + 2'd2);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  wire [3:0] pf;\n"
                       "  wire pg;\n"
                       "  renamed_concat r(.a(2'b11), .f(pf), .g(pg));\n"
                       "endmodule\n",
                       f),
            "a 5 f 9 g 3\n");
}

TEST(NonAnsiPortExpressionSimulation, ConcatPortAndTwoPortsOnOneInout) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module complex_ports({c, d}, .e(f));\n"
                       "  input c, d;\n"
                       "  output [3:0] f;\n"
                       "  assign f = {2'b10, c, d};\n"
                       "endmodule\n"
                       "module same_port(.a(i), .b(i));\n"
                       "  inout wire [3:0] i;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  wire [3:0] pe, w1, w2;\n"
                       "  assign w1 = 4'h6;\n"
                       "  complex_ports cp(2'b01, pe);\n"
                       "  same_port sp(w1, w2);\n"
                       "  initial #1 $display(\"pe %b w2 %h\", pe, w2);\n"
                       "endmodule\n",
                       f),
            "pe 1001 w2 6\n");
}

TEST(NonAnsiPortExpressionSimulation,
     ASignedVariableDeclarationMakesThePortSigned) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(f);\n"
                       "  output [7:0] f;\n"
                       "  logic signed [7:0] f;\n"
                       "  assign f = -8'sd3;\n"
                       "  initial #1 $display(\"%0d %0d\", f, f < 0);\n"
                       "endmodule\n"
                       "module t;\n  wire [7:0] w;\n  m u(w);\nendmodule\n",
                       f),
            "-3 1\n");
}

TEST(NonAnsiPortExpressionSimulation, ANamedConnectionReachesAnEscapedPort) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(\\a+b );\n"
                       "  input \\a+b ;\n"
                       "  initial #1 $display(\"%b\", \\a+b );\n"
                       "endmodule\n"
                       "module t;\n  wire w = 1'b1;\n"
                       "  child c(.\\a+b (w));\nendmodule\n",
                       f),
            "1\n");
}

TEST(NonAnsiPortExpressionSimulation,
     DISABLED_AConcatenatedPortCarriesValuesBothWays) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(.p({a, e}));\n"
                       "  input a;\n"
                       "  output e;\n"
                       "  assign e = ~a;\n"
                       "endmodule\n"
                       "module t;\n  wire [1:0] w;\n"
                       "  assign w[1] = 1'b1;\n  m u(w);\n"
                       "  initial #1 $display(\"%b %b\", u.a, w[0]);\n"
                       "endmodule\n",
                       f),
            "1 0\n");
}

std::string BodyPortWidth(const std::string& direction,
                          const std::string& override_by,
                          const std::string& after, SimFixture& f) {
  return RunCapture(
      "module m(a);\n"
      "  parameter W = 4;\n"
      "  localparam L = W + 1;\n"
      "  " +
          direction +
          " a;\n"
          "  initial $display(\"%0d\", $bits(a));\n"
          "endmodule\n"
          "module t;\n  wire [9:0] w;\n  m " +
          override_by + " u(w);\n" + after + "endmodule\n",
      f);
}

TEST(NonAnsiPortRangeOverride, AnInputRangeTakesTheOverride) {
  SimFixture f;
  EXPECT_EQ(BodyPortWidth("input [W-1:0]", "#(7)", "", f), "7\n");
}

TEST(NonAnsiPortRangeOverride, AnOutputRangeTakesTheOverride) {
  SimFixture f;
  EXPECT_EQ(BodyPortWidth("output [W-1:0]", "#(7)", "", f), "7\n");
}

TEST(NonAnsiPortRangeOverride, DISABLED_AnInoutRangeTakesTheOverride) {
  SimFixture f;
  EXPECT_EQ(BodyPortWidth("inout [W-1:0]", "#(7)", "", f), "7\n");
}

TEST(NonAnsiPortRangeOverride, ALocalparamRangeTakesTheOverride) {
  SimFixture f;
  EXPECT_EQ(BodyPortWidth("input [L-1:0]", "#(7)", "", f), "8\n");
}

TEST(NonAnsiPortRangeOverride, AnOverrideByNameReachesTheRange) {
  SimFixture f;
  EXPECT_EQ(BodyPortWidth("input [W-1:0]", "#(.W(7))", "", f), "7\n");
}

TEST(NonAnsiPortRangeOverride, ADefparamReachesTheRange) {
  SimFixture f;
  EXPECT_EQ(BodyPortWidth("input [W-1:0]", "", "  defparam u.W = 7;\n", f),
            "7\n");
}

TEST(NonAnsiPortRangeOverride, WithoutAnOverrideTheDefaultWidthHolds) {
  SimFixture f;
  EXPECT_EQ(BodyPortWidth("input [W-1:0]", "", "", f), "4\n");
}

TEST(NonAnsiPortRangeOverride, AnAnsiPortRangeTakesTheOverride) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m #(parameter W = 4)(input [W-1:0] a);\n"
                 "  initial $display(\"%0d\", $bits(a));\n"
                 "endmodule\n"
                 "module t;\n  wire [6:0] w;\n  m #(7) u(w);\nendmodule\n",
                 f),
      "7\n");
}

TEST(NonAnsiPortRangeOverride, AHeaderParameterReachesABodyPortRange) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m #(parameter W = 4)(a);\n"
                 "  input [W-1:0] a;\n"
                 "  initial $display(\"%0d\", $bits(a));\n"
                 "endmodule\n"
                 "module t;\n  wire [6:0] w;\n  m #(7) u(w);\nendmodule\n",
                 f),
      "7\n");
}

std::string BodyInterfacePortDesign(const std::string& keyword,
                                    const std::string& name,
                                    const std::string& type,
                                    const std::string& connection) {
  return keyword + " " + name + "(a);\n  " + type +
         " a;\n  initial #1 a.gnt = a.req;\n  initial #3;\nend" + keyword +
         "\n" +
         "module t;\n  simple_bus sb_intf();\n  initial sb_intf.req = 1;\n  " +
         name + " u(" + connection +
         ");\n  initial #2 $display(\"%b\", sb_intf.gnt);\nendmodule\n";
}

std::string RunInterfacePortDesign(const std::string& design, SimFixture& f) {
  return RunCapture(
      "interface simple_bus;\n"
      "  logic req, gnt;\n"
      "  modport target(input req, output gnt);\n"
      "endinterface\n" +
          design,
      f);
}

TEST(NonAnsiInterfacePorts,
     DISABLED_ABodyInterfacePortDenotesThePositionalActual) {
  SimFixture f;
  EXPECT_EQ(
      RunInterfacePortDesign(
          BodyInterfacePortDesign("module", "memMod", "simple_bus", "sb_intf"),
          f),
      "1\n");
}

TEST(NonAnsiInterfacePorts, DISABLED_ABodyInterfacePortDenotesTheNamedActual) {
  SimFixture f;
  EXPECT_EQ(RunInterfacePortDesign(
                BodyInterfacePortDesign("module", "memMod", "simple_bus",
                                        ".a(sb_intf)"),
                f),
            "1\n");
}

TEST(NonAnsiInterfacePorts, DISABLED_ABodyInterfacePortThroughAModport) {
  SimFixture f;
  EXPECT_EQ(RunInterfacePortDesign(
                BodyInterfacePortDesign("module", "memMod", "simple_bus.target",
                                        "sb_intf"),
                f),
            "1\n");
}

TEST(NonAnsiInterfacePorts,
     DISABLED_OneDeclarationBindsEachPortToItsOwnActual) {
  SimFixture f;
  EXPECT_EQ(RunInterfacePortDesign(
                "module memMod(a, b);\n"
                "  simple_bus a, b;\n"
                "  initial #1 begin a.gnt = 1; b.gnt = 0; end\n"
                "endmodule\n"
                "module t;\n  simple_bus x(), y();\n  memMod mem(y, x);\n"
                "  initial #2 $display(\"%b %b\", x.gnt, y.gnt);\nendmodule\n",
                f),
            "0 1\n");
}

TEST(NonAnsiInterfacePorts, DISABLED_AnInterfaceBodyDeclaresAnInterfacePort) {
  for (const char* type : {"simple_bus", "simple_bus.target"}) {
    SimFixture f;
    EXPECT_EQ(
        RunInterfacePortDesign(
            BodyInterfacePortDesign("interface", "outer", type, "sb_intf"), f),
        "1\n")
        << type;
  }
}

TEST(NonAnsiInterfacePorts, DISABLED_AProgramBodyDeclaresAnInterfacePort) {
  for (const char* type : {"simple_bus", "simple_bus.target"}) {
    SimFixture f;
    EXPECT_EQ(
        RunInterfacePortDesign(
            BodyInterfacePortDesign("program", "prog", type, "sb_intf"), f),
        "1\n")
        << type;
  }
}

TEST(NonAnsiInterfacePorts, AnAnsiInterfacePortDenotesItsActual) {
  SimFixture f;
  EXPECT_EQ(RunInterfacePortDesign(
                "module memMod(simple_bus a);\n"
                "  initial #1 a.gnt = a.req;\n"
                "endmodule\n"
                "module t;\n  simple_bus sb_intf();\n"
                "  initial sb_intf.req = 1;\n  memMod mem(sb_intf);\n"
                "  initial #2 $display(\"%b\", sb_intf.gnt);\nendmodule\n",
                f),
            "1\n");
}

std::string Replaced(std::string_view text, std::string_view mark,
                     std::string_view with) {
  std::string out(text);
  for (std::size_t at = out.find(mark); at != std::string::npos;
       at = out.find(mark, at + with.size())) {
    out.replace(at, mark.size(), with);
  }
  return out;
}

struct OverrideForm {
  std::string_view instance;
  std::string_view printed;
};

constexpr OverrideForm kOverrideForms[] = {
    {"d u();", "4 4 4 4\n"},
    {"d #(8) u();", "8 8 8 8\n"},
    {"d #(.N(8)) u();", "8 8 8 8\n"},
    {"d u(); defparam u.N = 8;", "8 8 8 8\n"},
};

void ExpectEveryPartOverridden(std::string_view kind, std::string_view param,
                               std::string_view head) {
  for (const OverrideForm& form : kOverrideForms) {
    const std::string kUnit =
        std::string(head) +
        "  initial #1 $display(\"%0d %0d %0d %0d\", $bits(p), $bits(q),\n"
        "                      $size(r), s);\n"
        "endKIND\n"
        "module t;\n  " +
        std::string(form.instance) + "\nendmodule\n";
    const std::string kSrc =
        Replaced(Replaced(kUnit, "KIND", kind), "PARAM", param);
    SCOPED_TRACE(kSrc);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), form.printed);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(PortParameterOverride, ReachesEveryPartOfAPortInEveryStyle) {
  for (std::string_view kind : {"module", "interface", "program"}) {
    for (std::string_view param :
         {"parameter N = 4", "parameter int N = 4", "parameter [7:0] N = 4"}) {
      for (std::string_view head :
           {"KIND d(p, q, r, s);\n  PARAM;\n  input [N-1:0] p;\n"
            "  output logic [N-1:0] q; output int r [N]; output int s = N;\n",
            "KIND d #(PARAM) (p, q, r, s);\n  input [N-1:0] p;\n"
            "  output logic [N-1:0] q; output int r [N]; output int s = N;\n",
            "KIND d #(PARAM) (input [N-1:0] p, output logic [N-1:0] q,\n"
            "                 output int r [N], output int s = N);\n"}) {
        ExpectEveryPartOverridden(kind, param, head);
      }
    }
  }
}

TEST(PortParameterOverride, AValueCrossesThePortAtItsOverriddenWidth) {
  for (std::string_view head :
       {"(q, p);\n  parameter N = 4;\n  input [N-1:0] q;\n"
        "  output [N-1:0] p;\n",
        " #(parameter N = 4) (input [N-1:0] q, output [N-1:0] p);\n"}) {
    for (std::string_view instance : {"d #(8) u(a, w);", "d #(.N(8)) u(a, w);",
                                      "d u(a, w); defparam u.N = 8;"}) {
      SCOPED_TRACE(instance);
      SimFixture f;
      EXPECT_EQ(RunCapture("module d" + std::string(head) +
                               "  assign p = q;\nendmodule\n"
                               "module t;\n"
                               "  reg [7:0] a = 200;\n  wire [7:0] w;\n  " +
                               std::string(instance) +
                               "\n  initial #1 $display(\"%0d\", w);\n"
                               "endmodule\n",
                           f),
                "200\n");
    }
  }
}

TEST(PortParameterOverride, ARealParameterSetsAPortsInitialValue) {
  for (std::string_view head :
       {"(p, q);\n  parameter real R = 2.6;\n  output real p = R;\n"
        "  output int q = R;\n",
        " #(parameter real R = 2.6) (output real p = R, output int q = "
        "R);\n"}) {
    for (const OverrideForm& form :
         {OverrideForm{"d u();", "2.60 3\n"},
          OverrideForm{"d #(1.5) u();", "1.50 2\n"},
          OverrideForm{"d u(); defparam u.R = 1.5;", "1.50 2\n"}}) {
      SCOPED_TRACE(form.instance);
      SimFixture f;
      EXPECT_EQ(RunCapture("module d" + std::string(head) +
                               "  initial #1 $display(\"%0.2f %0d\", p, q);\n"
                               "endmodule\nmodule t;\n  " +
                               std::string(form.instance) + "\nendmodule\n",
                           f),
                form.printed);
    }
  }
}

TEST(PortParameterOverride, ReachesSelectedAndExplicitPorts) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module s(a[7:4], a[3:0]);\n"
                       "  parameter N = 8;\n"
                       "  output [N-1:0] a;\n  assign a = 8'hA5;\n"
                       "endmodule\n"
                       "module e(.p(a));\n"
                       "  parameter N = 4;\n"
                       "  output [N-1:0] a;\n  assign a = 8'hC3;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  wire [3:0] x, y;\n  wire [7:0] w;\n"
                       "  s u(x, y);\n  e v(.p(w));\n  defparam v.N = 8;\n"
                       "  initial #1 $display(\"%h %h %b\", x, y, w);\n"
                       "endmodule\n",
                       f),
            "a 5 11000011\n");
}

TEST(PortParameterOverride, AnInputsDefaultTakesTheOverride) {
  for (std::string_view instance :
       {"d #(5) u();", "d u(); defparam u.N = 5;"}) {
    SCOPED_TRACE(instance);
    SimFixture f;
    EXPECT_EQ(
        RunCapture("module d #(parameter int N = 4) (input var int p = N);\n"
                   "  initial #1 $display(\"%0d\", p);\n"
                   "endmodule\nmodule t;\n  " +
                       std::string(instance) + "\nendmodule\n",
                   f),
        "5\n");
  }
}

TEST(PortParameterOverride, ADefparamLeavesATypeParametersPortAlone) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module d #(parameter type T = logic [2:0], parameter N = 4)\n"
                 "    (output T p, output [N-1:0] q);\n"
                 "  initial #1 $display(\"%0d %0d\", $bits(p), $bits(q));\n"
                 "endmodule\n"
                 "module t;\n  d u();\n  defparam u.N = 8;\nendmodule\n",
                 f),
      "3 8\n");
}

TEST(PortParameterOverride, ADefparamLeavesPortsWithoutANameAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module d({a, b}, {c, e}, q);\n"
                       "  parameter N = 4;\n"
                       "  input [1:0] a, b;\n  input [2:0] c, e;\n"
                       "  output [N-1:0] q;\n  assign q = {a, b, c, e};\n"
                       "  initial #1 $display(\"%b %b %b %b %b\",\n"
                       "                      a, b, c, e, q);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  wire [3:0] x = 4'b1001;\n"
                       "  wire [5:0] z = 6'b110010;\n"
                       "  wire [9:0] y;\n  d u(x, z, y);\n"
                       "  defparam u.N = 10;\n"
                       "  initial #2 $display(\"%b\", y);\n"
                       "endmodule\n",
                       f),
            "10 01 110 010 1001110010\n1001110010\n");
}

TEST(PortParameterOverride, ADefparamLeavesADynamicPortAlone) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module d #(parameter N = 4)\n"
                 "    (input var int p [], output [N-1:0] q);\n"
                 "  initial #1 $display(\"%0d %0d\", p.size(), $bits(q));\n"
                 "endmodule\n"
                 "module t;\n  int x [];\n  d u(x, );\n"
                 "  defparam u.N = 8;\nendmodule\n",
                 f),
      "0 8\n");
}

struct BodyNamedPort {
  std::string_view above;
  std::string_view port;
  std::string_view bits;
};

constexpr BodyNamedPort kBodyNamedPorts[] = {
    {"typedef logic [3:0] t;", "t p", "4"},
    {"typedef struct packed {logic [3:0] a; logic b;} t;", "t p", "5"},
    {"typedef enum logic [2:0] {A, B} t;", "t p", "3"},
    {"typedef logic [3:0] t0; typedef t0 [1:0] t;", "t p", "8"},
    {"parameter type t = logic [3:0];", "t p", "4"},
    {"localparam type t = logic [3:0];", "t p", "4"},
    {"import pk::*;", "t6 p", "6"},
    {"import pk::t6;", "t6 p", "6"},
    {"typedef enum {A = 3, B} e;", "[B-1:0] p", "4"},
    {"import pk::*;", "[A6-1:0] p", "6"},
    {"typedef logic [3:0] t;", "[$bits(t)-1:0] p", "4"},
    {"typedef enum {A = 3, B} e; parameter P = B;", "[P-1:0] p", "4"},
    {"parameter int N = 3; typedef logic [N-1:0] t;", "t p", "3"},
    {"typedef logic [3:0] t;", "t p [2]", "8"},
    {"typedef enum {A = 3, B} e;", "logic [1:0] p [B]", "8"},
    {"initial ;\n  typedef logic [3:0] t;", "t p", "4"},
    {"", "logic [3:0] p", "4"},
    {"", "pk::t6 p", "6"},
    {"", "[pk::A6-1:0] p", "6"},
    {"", "u3 p", "3"},
    {"", "[U5-1:0] p", "5"},
};

TEST(PortNamedByItsBody, TakesTheSizeTheBodysDeclarationsGive) {
  for (std::string_view kind : {"module", "interface", "program"}) {
    for (std::string_view direction : {"input", "output"}) {
      for (const BodyNamedPort& each : kBodyNamedPorts) {
        const std::string kSrc = Replaced(
            "package pk;\n  typedef logic [5:0] t6;\n"
            "  typedef enum {A6 = 6, B7} e6;\nendpackage\n"
            "typedef logic [2:0] u3;\ntypedef enum {U5 = 5} ue;\n"
            "KIND d(p);\n  " +
                std::string(each.above) + "\n  " + std::string(direction) +
                " " + std::string(each.port) +
                ";\n  initial #1 $display(\"%0d\", $bits(p));\nendKIND\n"
                "module t;\n  d u();\nendmodule\n",
            "KIND", kind);
        SCOPED_TRACE(kSrc);
        SimFixture f;
        EXPECT_EQ(RunCapture(kSrc, f), std::string(each.bits) + "\n");
        EXPECT_FALSE(f.has_errors);
      }
    }
  }
}

TEST(PortNamedByItsBody, HoldsValuesOfTheBodysType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module d(p, q, r);\n"
                       "  typedef real rt;\n"
                       "  typedef logic [3:0] at [2];\n"
                       "  typedef enum {A = 3, B} e;\n"
                       "  output rt p;\n  output at q;\n  output int r = B;\n"
                       "  initial begin p = 1.5; q[1] = 9; end\n"
                       "endmodule\n"
                       "module t;\n"
                       "  real x;\n  logic [3:0] y [2];\n  int z;\n"
                       "  d u(x, y, z);\n"
                       "  initial #1 $display(\"%0.2f %0d %0d\", x, y[1], z);\n"
                       "endmodule\n",
                       f),
            "1.50 9 4\n");
}

TEST(PortNamedByItsBody, AParameterThatReadsAnObjectAboveItKeepsItsValue) {
  for (std::string_view above :
       {"wire [5:0] w;\n  parameter P = $bits(w);\n",
        "wire [5:0] w;\n  typedef logic [$bits(w)-1:0] t;\n"
        "  localparam P = $bits(t);\n",
        "wire [5:0] w;\n"
        "  typedef struct packed {logic [$bits(w)-1:0] a;} t;\n"
        "  localparam P = $bits(t);\n",
        "wire [5:0] w;\n"
        "  typedef logic [1:0][$bits(w)-1:0] t;\n"
        "  localparam P = $bits(t) / 2;\n",
        "wire [5:0] w;\n"
        "  typedef struct {logic a [$bits(w)];} t;\n"
        "  localparam P = $bits(t);\n",
        "wire [5:0] w;\n"
        "  typedef struct packed {logic [1:0][$bits(w)-1:0] a;} t;\n"
        "  localparam P = $bits(t) / 2;\n",
        "wire [5:0] w;\n"
        "  typedef struct packed {\n"
        "    struct packed {logic [$bits(w)-1:0] a;} b;\n"
        "  } t;\n"
        "  localparam P = $bits(t);\n"}) {
    SCOPED_TRACE(above);
    SimFixture f;
    EXPECT_EQ(RunCapture("module d(q, p);\n  input [3:0] q;\n  " +
                             std::string(above) +
                             "  output p;\n"
                             "  initial #1 $display(\"%0d\", P);\n"
                             "endmodule\nmodule t;\n  d u();\nendmodule\n",
                         f),
              "6\n");
  }
}

TEST(NonAnsiPortExpressionSimulation,
     AnObjectNamedOnlyInAPortExpressionTakesItsTypeOperatorsEnumeration) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("enum { A = 3, B = 7 } e;\n"
                 "module sub(.q(p));\n"
                 "  input var type($unit::e) p;\n"
                 "  initial #1 $display(\"%s %0d\", p.name(), p.next());\n"
                 "endmodule\n"
                 "module top;\n"
                 "  var type($unit::e) x = B;\n"
                 "  sub u(x);\n"
                 "endmodule\n",
                 f),
      "B 3\n");
}

TEST(NonAnsiPortExpressionSimulation,
     PortExpressionObjectsTypedByAReferenceKeepTheirEnumeration) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef enum logic [2:0] { A = 1, B = 3, C = 6 } t;\n"
                 "module c(.p(i), .q(o));\n"
                 "  t k;\n"
                 "  input var type(k) i;\n"
                 "  output var type(k) o;\n"
                 "  initial begin\n"
                 "    o = C;\n"
                 "    #1 $display(\"%s %0d %s %0d\", i.name(), i.next(),\n"
                 "                o.name(), o.prev());\n"
                 "  end\n"
                 "endmodule\n"
                 "module m;\n"
                 "  t v = A;\n"
                 "  wire t w;\n"
                 "  c u(.p(v), .q(w));\n"
                 "  initial #2 $display(\"%s\", w.name());\n"
                 "endmodule\n",
                 f),
      "A 3 C 3\nC\n");
}

TEST(NonAnsiPortExpressionSimulation,
     APortExpressionObjectTypedLikeAnInlineEnumerationKeepsIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c(.q(o));\n"
                       "  enum logic [3:0] {D = 2, E = 9, F = 12} v;\n"
                       "  output var type(v) o;\n"
                       "  initial begin\n"
                       "    o = E;\n"
                       "    $display(\"%s %0d %0d\", o.name(), o.next(), "
                       "o.prev());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "E 12 2\n");
}

TEST(NonAnsiPortExpressionSimulation,
     UnnamedElementsAndAConcatenationDriveTheirWholeWidth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(r[0], r[2:1], {b, c});\n"
                       "  output [3:0][4:0] r;\n"
                       "  output [3:0] b;\n"
                       "  output [2:0] c;\n"
                       "  assign r = {5'd17, 5'd18, 5'd19, 5'd20};\n"
                       "  assign b = 4'd9;\n"
                       "  assign c = 3'd5;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  wire [4:0] x;\n"
                       "  wire [9:0] y;\n"
                       "  wire [6:0] z;\n"
                       "  m u(x, y, z);\n"
                       "  initial #1 $display(\"%0d %0d %0d\", x, y, z);\n"
                       "endmodule\n",
                       f),
            "20 595 77\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonAnsiPortExpressionSimulation,
     AnUnnamedSelectLeavesItsVectorSignedAndTwoState) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(c[7:4], c[3:0], b[1:0]);\n"
                       "  input signed [7:0] c;\n"
                       "  output bit [3:0] b;\n"
                       "  initial #1 $display(\"%0d %b\", c, b);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  wire [1:0] w;\n"
                       "  m u(4'hF, 4'h6, w);\n"
                       "endmodule\n",
                       f),
            "-10 0000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PortParameterOverride, ReachesTheExpressionsOfPortsWithoutAName) {
  for (std::string_view instance :
       {"d #(8) u(q, z);", "d u(q, z); defparam u.N = 8;"}) {
    SCOPED_TRACE(instance);
    SimFixture f;
    EXPECT_EQ(RunCapture("module d(r[0], {b, c});\n"
                         "  parameter N = 4;\n"
                         "  output [1:0][N-1:0] r;\n"
                         "  output [N-1:0] b;\n"
                         "  output [2:0] c;\n"
                         "  assign r = 16'hC35A;\n"
                         "  assign b = 200;\n"
                         "  assign c = 5;\n"
                         "endmodule\n"
                         "module t;\n"
                         "  wire [7:0] q;\n"
                         "  wire [10:0] z;\n  " +
                             std::string(instance) +
                             "\n  initial #1 $display(\"%h %0d\", q, z);\n"
                             "endmodule\n",
                         f),
              "5a 1605\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(RedeclaredPortType, AnInputTakesTheTypeItsBodyDeclares) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct packed {logic [3:0] hi; bit [3:0] lo;} pair;
  typedef enum {a, b} letter;
endpackage
module c(r, e, s, q, l);
  import p::*;
  input r;
  input e;
  input [3:0] s;
  input q;
  input l;
  real r;
  int e;
  logic signed [3:0] s;
  pair q;
  letter l;
  initial #1 $display("%0.1f %0d %0d %0d %s", r, e, s, q.lo, l.name());
endmodule
module t;
  import p::*;
  real r = 2.5;
  int e = 7;
  logic signed [3:0] s = -2;
  pair q = '{5, 3};
  letter l = b;
  c u(.r, .e, .s, .q, .l);
  c v(.*);
  c w(.r(r), .e(e), .s(s), .q(q), .l(l));
endmodule
)",
                       f),
            "2.5 7 -2 3 b\n2.5 7 -2 3 b\n2.5 7 -2 3 b\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RedeclaredPortType, AnOutputTakesTheTypeItsBodyDeclares) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module c(r, e);
  output r, e;
  real r;
  int e;
  initial begin
    r = 1.5;
    e = 9;
  end
endmodule
module t;
  real r;
  int e;
  c u(.r(r), .e(e));
  initial #1 $display("%0.1f %0d", r, e);
endmodule
)",
                       f),
            "1.5 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonAnsiPortExpressionSimulation,
     AVectorBehindAPortTakesTheSignOfItsNamedType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef logic signed [7:0] octet;
module c(a[7:0]);
  input octet a;
  initial #1 $display("%0d %b", a, a < 0);
endmodule
module d({a, b});
  input octet a, b;
  initial #2 $display("%0d %b %0d %b", a, a < 0, b, b < 0);
endmodule
module e(.p(a));
  input octet a;
  initial #3 $display("%0d %b", a, a < 0);
endmodule
module t;
  logic [7:0] k = 253, l = 252;
  c u(k);
  d v({k, l});
  e w(k);
endmodule
)",
                       f),
            "-3 1\n-3 1 -4 1\n-3 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonAnsiPortExpressionSimulation,
     ABitAndAnOutputSliceLeaveTheirVectorSigned) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef logic signed [7:0] octet;
typedef logic [7:0] plain;
module c(a[7], k[7]);
  input octet a;
  input plain k;
  logic [8:0] w, v;
  initial begin
    #1 w = a;
    v = k;
    $display("%b %b", w[8], v[8]);
  end
endmodule
module d(q[7:0]);
  output octet q;
  initial begin
    q = -3;
    #2 $display("%0d %b", q, q < 0);
  end
endmodule
module t;
  logic one = 1;
  wire signed [7:0] q;
  c u(one, one);
  d v(q);
  initial #3 $display("%0d", q);
endmodule
)",
                       f),
            "1 0\n-3 1\n-3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonAnsiPortExpressionSimulation, AVectorBehindASliceKeepsItsOwnSign) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef logic [7:0] plain;
module c(a[7:0]);
  input plain a;
  initial #1 $display("%0d %b", a, a < 0);
endmodule
module d(a[7:0]);
  input signed [7:0] a;
  initial #2 $display("%0d %b", a, a < 0);
endmodule
module e(a[7:0]);
  input [7:0] a;
  initial #3 $display("%0d %b", a, a < 0);
endmodule
module t;
  logic [7:0] k = 253;
  c u(k);
  d v(k);
  e w(k);
endmodule
)",
                       f),
            "253 0\n-3 1\n253 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct RedeclaredWithItsRange {
  const char* design;
  const char* printed;
};

TEST(RedeclaredPortRange, ATypeOfThePortsOwnRangeIsAccepted) {
  const RedeclaredWithItsRange kDesigns[] = {
      {R"(module c(a);
  typedef logic [7:0] octet;
  input [7:0] a;
  octet a;
  initial #1 $display("%0d", a);
endmodule
module t;
  logic [7:0] a = 200;
  c u(.a);
endmodule
)",
       "200\n"},
      {R"(module c(a);
  typedef logic [0:1] turned;
  input [0:1] a;
  turned a;
  initial #1 $display("%b%b", a[0], a[1]);
endmodule
module t;
  c u(2'b01);
endmodule
)",
       "01\n"},
      {R"(module c(a);
  input [7:0] a;
  byte a;
  initial #1 $write("%0d ", a);
endmodule
module t;
  byte a = -3;
  c u(.a);
  initial #2 $display("%0d", a);
endmodule
)",
       "-3 -3\n"},
  };
  for (const RedeclaredWithItsRange& each : kDesigns) {
    SCOPED_TRACE(each.design);
    SimFixture f;
    EXPECT_EQ(RunCapture(each.design, f), each.printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

}  // namespace
