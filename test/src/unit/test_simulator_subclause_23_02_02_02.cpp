#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_designs_printing.h"

using namespace delta;

namespace {

TEST(AnsiExplicitlyNamedPortSimulation, PortsCarryTheirPortExpressions) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module mymod(output .P1(r[3:0]), output .P2(r[7:4]), "
                       "ref .Y(x), input R);\n"
                       "  logic [7:0] r = 8'hA5;\n"
                       "  int x;\n"
                       "  initial #1 x = 77;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  wire [3:0] p1, p2;\n"
                       "  int y;\n"
                       "  mymod m(.P1(p1), .P2(p2), .Y(y), .R(1'b1));\n"
                       "  initial #2 $display(\"P1 %0d P2 %0d Y %0d R %0d\", "
                       "p1, p2, y, m.R);\n"
                       "endmodule\n",
                       f),
            "P1 5 P2 10 Y 77 R 1\n");
}

TEST(AnsiExplicitlyNamedPortSimulation, InputReachesItsExpressionAndConcat) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(input .Q(s[3:0]), output .C({a, b}));\n"
                       "  logic [7:0] s;\n"
                       "  logic [1:0] a = 2'b10;\n"
                       "  logic b = 1'b1;\n"
                       "  initial #1 $display(\"s %b\", s[3:0]);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic [3:0] q = 4'hA;\n"
                       "  wire [2:0] c;\n"
                       "  m u(.Q(q), .C(c));\n"
                       "  initial #2 $display(\"c %b\", c);\n"
                       "endmodule\n",
                       f),
            "s 1010\nc 101\n");
}

TEST(ExplicitAnsiPortRun, AStructureMemberDrivesTheOutput) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(output .M(s.hi));\n"
                       "  struct packed { logic [3:0] hi, lo; } s;\n"
                       "  assign s = 8'hA5;\n"
                       "endmodule\n"
                       "module t;\n  wire [3:0] w;\n  m u(w);\n"
                       "  initial #1 $display(\"%h\", w);\nendmodule\n",
                       f),
            "a\n");
}

TEST(ExplicitAnsiPortRun, AnArrayElementCarriesAValueEachWay) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(output .E(arr[1]), input .I(arr2[0]));\n"
                       "  logic [3:0] arr [2];\n"
                       "  wire [3:0] arr2 [2];\n"
                       "  assign arr[1] = 4'd6;\n"
                       "  initial #1 $display(\"in %0d\", arr2[0]);\n"
                       "endmodule\n"
                       "module t;\n  wire [3:0] w;\n  m u(w, 4'd9);\n"
                       "  initial #2 $display(\"out %0d\", w);\nendmodule\n",
                       f),
            "in 9\nout 6\n");
}

TEST(ExplicitAnsiPortRun, DISABLED_AnAssignmentPatternDrivesTheOutput) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(output .A('{x, y}));\n"
                       "  logic [3:0] x, y;\n"
                       "  assign x = 4'd1;\n"
                       "  assign y = 4'd2;\n"
                       "endmodule\n"
                       "module t;\n  wire [3:0] w [2];\n  m u(w);\n"
                       "  initial #1 $display(\"%0d %0d\", w[0], w[1]);\n"
                       "endmodule\n",
                       f),
            "1 2\n");
}

TEST(ExplicitAnsiPortRun, DISABLED_AnAssignmentPatternTakesTheInput) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(input .A('{x, y}));\n"
                       "  wire [3:0] x, y;\n"
                       "  initial #1 $display(\"%0d %0d\", x, y);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  logic [3:0] w [2] = '{4'd3, 4'd4};\n"
                       "  m u(w);\nendmodule\n",
                       f),
            "3 4\n");
}

TEST(ExplicitAnsiPortRun, AnInterfaceHeaderCarriesSlicesEachWay) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc(output .P(r[3:0]), input .Q(s[1:0]));\n"
                       "  logic [7:0] r;\n"
                       "  wire [3:0] s;\n"
                       "  assign r = 8'h5C;\n"
                       "  initial #1 $display(\"in %b\", s[1:0]);\n"
                       "endinterface\n"
                       "module t;\n  wire [3:0] p;\n  ifc u(p, 2'b10);\n"
                       "  initial #2 $display(\"out %h\", p);\nendmodule\n",
                       f),
            "in 10\nout c\n");
}

TEST(ExplicitAnsiPortRun, AProgramHeaderCarriesSlicesEachWay) {
  SimFixture f;
  EXPECT_EQ(RunCapture("program prg(output .P(r[7:4]), input .Q(s[3:2]));\n"
                       "  logic [7:0] r;\n"
                       "  wire [3:0] s;\n"
                       "  assign r = 8'hC5;\n"
                       "  initial #1 $display(\"in %b\", s[3:2]);\n"
                       "  initial #3;\n"
                       "endprogram\n"
                       "module t;\n  wire [3:0] p;\n  prg u(p, 2'b01);\n"
                       "  initial #2 $display(\"out %h\", p);\nendmodule\n",
                       f),
            "in 01\nout c\n");
}

struct InitialValue {
  std::string_view type;
  std::string_view value;
  std::string_view printed;
};

constexpr InitialValue kInitialValues[] = {
    {"real", "3", "3.00"},
    {"real", "32'd7", "7.00"},
    {"real", "-3", "-3.00"},
    {"real", "1.5", "1.50"},
    {"realtime", "N", "4.00"},
    {"shortreal", "1.5", "1.50"},
    {"shortreal", "-3", "-3.00"},
    {"shortreal", "2.0*1.25", "2.50"},
    {"rt", "3", "3.00"},
    {"rs", "1.5", "1.50"},
    {"rs", "N", "4.00"},
    {"int", "1.5", "2.00"},
    {"int", "-1.5", "-2.00"},
    {"int", "1.4", "1.00"},
    {"byte", "2.5", "3.00"},
    {"logic [7:0]", "R", "3.00"},
    {"it", "0.5", "1.00"},
    {"real", "L", "1.50"},
    {"int", "L", "2.00"},
    {"int", "R + L", "4.00"},
    {"int", "N + R", "7.00"},
    {"int", "-N", "-4.00"},
    {"int", "~N", "-5.00"},
    {"int", "N == 4 ? R : N", "3.00"},
    {"int", "N > 5 ? N : R", "3.00"},
    {"int", "N == 4 ? N : 7", "4.00"},
    {"int", "7", "7.00"},
};

struct InitialValueForm {
  std::string_view before;
  std::string_view after;
  std::string_view end;
};

constexpr InitialValueForm kInitialValueForms[] = {
    {"module d #(parameter int N = 4, parameter real R = 2.6, localparam "
     "shortreal L = 1.5) (output ",
     ");\n", "endmodule\n"},
    {"module d(p);\n  parameter int N = 4;\n  parameter real R = 2.6;\n  "
     "localparam shortreal L = 1.5;\n  output ",
     ";\n", "endmodule\n"},
    {"interface d #(parameter int N = 4, parameter real R = 2.6, localparam "
     "shortreal L = 1.5) (output ",
     ");\n", "endinterface\n"},
    {"program d #(parameter int N = 4, parameter real R = 2.6, localparam "
     "shortreal L = 1.5) (output ",
     ");\n", "endprogram\n"},
};

TEST(PortInitialValueSim, IsConvertedToThePortsType) {
  for (const InitialValue& each : kInitialValues) {
    for (const InitialValueForm& form : kInitialValueForms) {
      const std::string kSrc = std::format(
          "typedef real rt;\ntypedef shortreal rs;\ntypedef int it;\n"
          "{}{} p = {}{}"
          "  real shown;\n"
          "  initial begin\n"
          "    #1 shown = p;\n"
          "    $display(\"%0.2f\", shown);\n"
          "  end\n"
          "{}module t;\n  d u();\nendmodule\n",
          form.before, each.type, each.value, form.after, form.end);
      SCOPED_TRACE(kSrc);
      SimFixture f;
      EXPECT_EQ(RunCapture(kSrc, f), std::string(each.printed) + "\n");
    }
  }
}

TEST(PortInitialValueSim, AnInputsDefaultIsConvertedToThePortsType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module d #(parameter real R = 2.6, parameter shortreal S = 1.5)\n"
          "    (input var int a = R, input var int b = S,\n"
          "     input logic [7:0] c = R + S, input var real e = 3);\n"
          "  initial #1 $display(\"%0d %0d %0d %0.2f\", a, b, c, e);\n"
          "endmodule\n"
          "module t;\n  d u();\nendmodule\n",
          f),
      "3 2 4 3.00\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PortInitialValueSim, AValueOfThePortsOwnKindIsKept) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module d(output string s = \"ab\", output int n = 7);\n"
                       "  initial #1 $display(\"%s %0d\", s, n);\n"
                       "endmodule\n"
                       "module t;\n  d u();\nendmodule\n",
                       f),
            "ab 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct CrossingValue {
  std::string_view type;
  std::string_view value;
  std::string_view format;
  std::string_view printed;
};

constexpr CrossingValue kCrossingValues[] = {
    {"real", "2.5", "%0.2f", "2.50"}, {"string", "\"abc\"", "%s", "abc"},
    {"state_t", "BUSY", "%0d", "6"},  {"pair_t", "5'b10110", "%b", "10110"},
    {"int", "-5", "%0d", "-5"},       {"bit [2:0]", "3'd5", "%0d", "5"},
};

constexpr std::string_view kCrossingTypes =
    "typedef enum logic [2:0] { IDLE = 1, BUSY = 6 } state_t;\n"
    "typedef struct packed { logic [3:0] hi; logic lo; } pair_t;\n";

TEST(ExplicitAnsiPortRun, AVariableOfEachTypeDrivesTheOutput) {
  for (const CrossingValue& each : kCrossingValues) {
    const std::string kSrc = std::format(
        "{0}module m(output .P(v));\n  {1} v = {2};\nendmodule\n"
        "module t;\n  {1} w;\n  m u(.P(w));\n"
        "  initial #1 $display(\"{3}\", w);\nendmodule\n",
        kCrossingTypes, each.type, each.value, each.format);
    SCOPED_TRACE(kSrc);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), std::string(each.printed) + "\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(ExplicitAnsiPortRun, AVariableOfEachTypeTakesTheInput) {
  for (const CrossingValue& each : kCrossingValues) {
    const std::string kSrc = std::format(
        "{0}module m(input .P(v));\n  {1} v;\n"
        "  initial #1 $display(\"{3}\", v);\nendmodule\n"
        "module t;\n  {1} w = {2};\n  m u(.P(w));\nendmodule\n",
        kCrossingTypes, each.type, each.value, each.format);
    SCOPED_TRACE(kSrc);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), std::string(each.printed) + "\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

struct DrivenExpression {
  std::string_view declared;
  std::string_view expression;
  std::string_view printed;
};

constexpr std::string_view kNines = "logic [3:0] a = 9, b = 9;";
constexpr std::string_view kWords =
    "logic [3:0][4:0] r = {5'd17, 5'd18, 5'd19, 5'd20};";

constexpr DrivenExpression kDrivenExpressions[] = {
    {kNines, "a + b", "2"},
    {kNines, "a - 4'd10", "15"},
    {kNines, "K", "19"},
    {kWords, "r[0]", "20"},
    {kWords, "r[1:0]", "628"},
    {kWords, "r[1 +: 2]", "595"},
    {kWords, "r[2][1]", "1"},
    {"logic signed [3:0] s [2] = '{3, -6};", "s[1]", "-6"},
};

TEST(ExplicitAnsiPortRun, AnExpressionDrivesTheOutputAtItsOwnWidth) {
  for (const DrivenExpression& each : kDrivenExpressions) {
    const std::string kSrc = std::format(
        "module m #(parameter logic [4:0] K = 19) (output .P({}));\n"
        "  {}\nendmodule\n"
        "module t;\n  int w;\n  m u(.P(w));\n"
        "  initial #1 $display(\"%0d\", w);\nendmodule\n",
        each.expression, each.declared);
    SCOPED_TRACE(kSrc);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), std::string(each.printed) + "\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(ExplicitAnsiPortRun, ElementsOfAPackedArrayTakeTheirInputs) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(input .P(r[2]), input .Q(r[1:0]));\n"
                       "  wire [3:0][4:0] r;\n"
                       "  initial #1 $display(\"%0d %0d %0d %b\",\n"
                       "                      r[2], r[1], r[0], r[3]);\n"
                       "endmodule\n"
                       "module t;\n  m u(.P(5'd18), .Q(10'd628));\n"
                       "endmodule\n",
                       f),
            "18 19 20 zzzzz\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExplicitAnsiPortRun, AnEventConnectedToAPortWakesItsWaiter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(input .E(ev));\n"
                       "  event ev;\n"
                       "  initial @(ev) $display(\"woken %0d\", $time);\n"
                       "endmodule\n"
                       "module t;\n  event go;\n  m u(.E(go));\n"
                       "  initial #3 -> go;\nendmodule\n",
                       f),
            "woken 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExplicitAnsiPortRun, AHandleConnectedToAPortNamesItsObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class box; int v; endclass\n"
                       "module m(input .H(h));\n"
                       "  box h;\n"
                       "  initial #2 $display(\"%0d\", h.v);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  box a, b;\n"
                       "  m u(.H(b));\n"
                       "  initial begin\n"
                       "    a = new;\n"
                       "    b = new;\n"
                       "    a.v = 3;\n"
                       "    b.v = 7;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExplicitAnsiPortRun, APortWithoutAnExpressionLeavesItsNeighboursAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(input .N(), output .Q(v));\n"
                       "  logic [3:0] v = 9;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  wire [3:0] q;\n"
                       "  m u(.N(1'b1), .Q(q));\n"
                       "  initial #1 $display(\"%0d\", q);\n"
                       "endmodule\n",
                       f),
            "9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExplicitAnsiPortRun, APortFollowsTheParameterThatSizesItsExpression) {
  for (std::string_view instance :
       {"d #(8) u(.E(x + y), .S(s), .R(q));",
        "d u(.E(x + y), .S(s), .R(q)); defparam u.N = 8;"}) {
    SCOPED_TRACE(instance);
    SimFixture f;
    EXPECT_EQ(
        RunCapture(std::format("module d(input .E(arr[1]), output .S(a + b),\n"
                               "         output .R(r[0]));\n"
                               "  parameter N = 4;\n"
                               "  logic [N-1:0] arr [2];\n"
                               "  logic [N-1:0] a, b;\n"
                               "  logic [1:0][N-1:0] r;\n"
                               "  assign a = 9;\n"
                               "  assign b = 9;\n"
                               "  assign r = 16'hC35A;\n"
                               "  initial #1 $display(\"%0d\", arr[1]);\n"
                               "endmodule\n"
                               "module t;\n"
                               "  logic [3:0] x = 8, y = 8;\n"
                               "  wire [15:0] s;\n"
                               "  wire [7:0] q;\n"
                               "  {}\n"
                               "  initial #2 $display(\"%0d %h\", s, q);\n"
                               "endmodule\n",
                               instance),
                   f),
        "16\n18 5a\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

struct PrintingDesign {
  const char* design;
  const char* printed;
};

TEST(AnsiExplicitPortName, IsFreeInTheBody) {
  const PrintingDesign kDesigns[] = {
      {R"(module leaf(output o);
  assign o = 1;
endmodule
module ansi(input .w(x), output .v(y));
  wire x, y;
  leaf w(.o(y));
endmodule
module t;
  wire q;
  ansi n(.w(1'b0), .v(q));
  initial #1 $display("%b %b", q, n.x);
endmodule
)",
       "1 0\n"},
      {R"(module mid(input .w(x));
  wire x;
  logic [7:0] w;
  localparam int B = $bits(w);
  initial begin
    w = 8'hA5;
    #1 $display("%h %0d %h %b", w, B, w[7:4], x);
  end
endmodule
module t;
  mid m(.w(1'b1));
endmodule
)",
       "a5 8 a 1\n"},
  };
  for (const PrintingDesign& each : kDesigns) {
    SCOPED_TRACE(each.design);
    SimFixture f;
    EXPECT_EQ(RunCapture(each.design, f), each.printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(AnsiExplicitInout, PassesTheNetsBehindIt) {
  ExpectEachPrints({
      {R"(module mid(inout .w(x), output .v(y));
  wire x, y;
  assign x = 0;
  assign y = 1;
endmodule
module t;
  wire p, q;
  mid m(.w(p), .v(q));
  initial #1 $display("%b %b", p, q);
endmodule
)",
       "0 1\n"},
      {R"(module mid(inout .w({a, b}));
  wire a, b;
  assign a = 1;
  assign b = 0;
endmodule
module t;
  wire [1:0] p;
  mid m(.w(p));
  initial #1 $display("%b", p);
endmodule
)",
       "10\n"},
      {R"(module mid(inout .w(x[1]));
  wire [1:0] x;
  assign x = 2'b10;
endmodule
module t;
  wire p;
  mid m(.w(p));
  initial #1 $display("%b", p);
endmodule
)",
       "1\n"},
      {R"(module mid(inout x, inout .w(x));
  assign x = 1;
endmodule
module t;
  wire p, q;
  mid m(.x(p), .w(q));
  initial #1 $display("%b %b", p, q);
endmodule
)",
       "1 1\n"},
      {R"(module mid(x);
  inout x;
  if (1) begin : g
    logic [7:0] x = 8'hA5;
  end
  initial #1 $display("%b %h", x, g.x);
endmodule
module t;
  wire p;
  assign p = 1;
  mid m(.x(p));
endmodule
)",
       "1 a5\n"},
      {R"(module mid(ref .w(x));
  logic x;
  initial x = 1;
endmodule
module t;
  logic p = 0;
  mid m(.w(p));
  initial #1 $display("%b %b", m.x, p);
endmodule
)",
       "1 1\n"},
  });
}

TEST(ArrayBehindAnExplicitPort, DISABLED_AnOutputPassesEachElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module nets(output .w(u));
  wire u [2];
  assign u[1] = 1;
  assign u[0] = 0;
endmodule
module variables(output .w(u));
  logic [7:0] u [2];
  initial begin
    u[0] = 8'ha5;
    u[1] = 8'h3c;
  end
endmodule
module t;
  wire p [2];
  wire [7:0] q [2];
  nets m(.w(p));
  variables v(.w(q));
  initial #1 $display("%b %b %h %h", p[1], p[0], q[0], q[1]);
endmodule
)",
                       f),
            "1 0 a5 3c\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayBehindAnExplicitPort, DISABLED_AnInputTakesEachElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(input .w(u));
  wire [7:0] u [2];
  initial #1 $display("%h %h", u[0], u[1]);
endmodule
module t;
  logic [7:0] p [2];
  initial begin
    p[0] = 8'ha5;
    p[1] = 8'h3c;
  end
  mid m(.w(p));
endmodule
)",
                       f),
            "a5 3c\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayBehindAnExplicitPort, DISABLED_AnInoutJoinsEachElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(inout .w(u));
  wire u [2];
  assign u[1] = 1;
  initial #1 $display("%b %b", u[1], u[0]);
endmodule
module t;
  wire p [2];
  assign p[0] = 0;
  mid m(.w(p));
  initial #2 $display("%b %b", p[1], p[0]);
endmodule
)",
                       f),
            "1 0\n1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayBehindAnExplicitPort, DISABLED_ARefStandsForEachElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(ref .w(u));
  int u [2];
  initial begin
    u[0] = 7;
    u[1] = 9;
  end
endmodule
module t;
  int p [2];
  mid m(.w(p));
  initial #1 $display("%0d %0d", p[0], p[1]);
endmodule
)",
                       f),
            "7 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayBehindAnExplicitPort, DISABLED_LeftIndexMeetsLeftIndex) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(output .w(u), input .x(v));
  wire [7:0] u [1:0];
  wire [7:0] v [4:3];
  assign u[1] = 8'ha5;
  assign u[0] = 8'h3c;
  initial #2 $display("%h %h", v[4], v[3]);
endmodule
module t;
  wire [7:0] p [2];
  mid m(.w(p), .x(p));
  initial #1 $display("%h %h", p[0], p[1]);
endmodule
)",
                       f),
            "a5 3c\na5 3c\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayBehindAnExplicitPort,
     DISABLED_OneDeclaredInTheBodyPassesEachElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(.w(u));
  output wire u [2];
  assign u[1] = 1;
  assign u[0] = 0;
endmodule
module t;
  wire p [2];
  mid m(.w(p));
  initial #1 $display("%b %b", p[1], p[0]);
endmodule
)",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectBehindAnExplicitPort, ABitPastTheNetStandsForNone) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(inout .w(x[2:1]));
  wire [1:0] x;
  assign x = 2'b10;
endmodule
module t;
  wire [1:0] p;
  mid m(.w(p));
  initial #1 $display("%b %b", p[0], m.x);
endmodule
)",
                       f),
            "1 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectBehindAnExplicitPort, BitsPastTheNetStandForNone) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(inout .w(x[1:0]));
  wire [2:1] x;
  assign x = 2'b01;
endmodule
module t;
  wire [1:0] p;
  mid m(.w(p));
  initial #1 $display("%b %b", p[1], m.x);
endmodule
)",
                       f),
            "1 01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
