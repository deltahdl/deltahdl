#include <gtest/gtest.h>

#include <format>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ImplicitNamedPortConnectionSimulation, ImplicitInputPropagatesValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] a, b;\n"
      "  assign a = 8'hAB;\n"
      "  child u0(.a, .b);\n"
      "endmodule\n",
      f, "b");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
}

TEST(ImplicitNamedPortConnectionSimulation, MixedImplicitAndExplicitPropagate) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a, input logic [7:0] b,\n"
      "             output logic [7:0] c);\n"
      "  assign c = a + b;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] a, c;\n"
      "  assign a = 8'd10;\n"
      "  child u0(.a, .b(8'd20), .c);\n"
      "endmodule\n",
      f, "c");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 30u);
}

TEST(ImplicitNamedPortConnectionSimulation,
     ImplicitConnectionUsesSignalNotDefault) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a = 8'hFF, output logic [7:0] q);\n"
      "  assign q = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] a, q;\n"
      "  assign a = 8'h0A;\n"
      "  child u0(.a, .q);\n"
      "endmodule\n",
      f, "q");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x0Au);
}

TEST(ImplicitNamedPortConnectionSimulation,
     ImplicitConnectionPropagatesNetOperand) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a, output logic [7:0] q);\n"
      "  assign q = a;\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] a;\n"
      "  logic [7:0] q;\n"
      "  assign a = 8'h3C;\n"
      "  child u0(.a, .q);\n"
      "endmodule\n",
      f, "q");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x3Cu);
}

TEST(ImplicitNamedPortConnectionSimulation, ConnectionReachesAnImportedName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  logic [7:0] a = 8'h3C;\n"
                 "  logic [7:0] b = 8'h5A;\n"
                 "endpackage\n"
                 "module child(input logic [7:0] a, input logic [7:0] b);\n"
                 "  initial #1 $display(\"%h %h\", a, b);\n"
                 "endmodule\n"
                 "module top;\n"
                 "  import p::a;\n"
                 "  import p::*;\n"
                 "  child u0(.a, .b);\n"
                 "endmodule\n",
                 f),
      "3c 5a\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitNamedConnectionRun, AnEarlierImplicitNetIsTheConnectionsTarget) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c(input a);\n"
                       "  initial #1 $display(\"%b\", a);\n"
                       "endmodule\n"
                       "module t;\n  assign a = 1'b1;\n  c u(.a);\nendmodule\n",
                       f),
            "1\n");
}

const char* const kEnds =
    "module leaf(output logic [7:0] y);\n"
    "  assign y = 8'h5A;\n"
    "endmodule\n"
    "module sink(input logic [7:0] y);\n"
    "  initial #2 $display(\"%h\", y);\n"
    "endmodule\n"
    "module dsink(input logic [7:0] y = 8'h11);\n"
    "  initial #2 $display(\"%h\", y);\n"
    "endmodule\n"
    "module pair(output logic [7:0] y [2]);\n"
    "  assign y = '{8'h12, 8'h34};\n"
    "endmodule\n"
    "module both(inout wire [7:0] y);\n"
    "  assign y = 8'h29;\n"
    "endmodule\n"
    "module share(ref logic [7:0] y);\n"
    "  initial #2 $display(\"%h\", y);\n"
    "endmodule\n"
    "module count(input integer y);\n"
    "  initial #2 $display(\"%0d\", y);\n"
    "endmodule\n"
    "module real_sink(input var real y);\n"
    "  initial #2 $display(\"%g\", y);\n"
    "endmodule\n"
    "module short_sink(input var shortreal y);\n"
    "  initial #2 $display(\"%g\", y);\n"
    "endmodule\n"
    "module text_sink(input var string y);\n"
    "  initial #2 $display(\"%s\", y);\n"
    "endmodule\n"
    "interface held;\n"
    "  logic [7:0] v = 8'h3C;\n"
    "endinterface\n"
    "module view(held y);\n"
    "  initial #2 $display(\"%h\", y.v);\n"
    "endmodule\n"
    "package p;\n"
    "  logic [7:0] y = 8'h66;\n"
    "  logic [7:0] z = 8'h67;\n"
    "endpackage\n"
    "package q;\n"
    "  parameter logic [7:0] y = 8'h44;\n"
    "  typedef enum logic [7:0] {c = 8'h55} e_t;\n"
    "endpackage\n"
    "module enum_sink(input q::e_t c);\n"
    "  initial #2 $display(\"%h\", c);\n"
    "endmodule\n";

struct ConnectedRun {
  std::string body;
  std::string shown;
};

std::string WithConnections(std::string body, std::string_view connection) {
  for (auto at = body.find("(@)"); at != std::string::npos;
       at = body.find("(@)", at)) {
    body.replace(at, 3, std::format("({})", connection));
  }
  return body;
}

void ExpectConnectedRuns(const std::vector<ConnectedRun>& runs,
                         std::initializer_list<const char*> connections) {
  for (const ConnectedRun& each : runs) {
    for (const char* connection : connections) {
      SimFixture f;
      EXPECT_EQ(RunCapture(kEnds + WithConnections(each.body, connection), f),
                each.shown)
          << connection << "\n"
          << each.body;
      EXPECT_FALSE(f.diag.HasErrors()) << connection << "\n" << each.body;
    }
  }
}

TEST(ImplicitConnectionInAGenerateBlock, ReachesWhatTheBlockDeclares) {
  const std::string kShow = "initial #2 $display(\"%h\", y);";
  ExpectConnectedRuns(
      {{"module t;\n  if (1) begin : g\n    logic [7:0] y;\n    leaf u(@);\n" +
            kShow + "\n  end\nendmodule\n",
        "5a\n"},
       {"module t;\n  if (1) begin\n    logic [7:0] y;\n    leaf u(@);\n" +
            kShow + "\n  end\nendmodule\n",
        "5a\n"},
       {"module t;\n  if (0) begin : g\n  end else begin : h\n"
        "    logic [7:0] y;\n    leaf u(@);\n" +
            kShow + "\n  end\nendmodule\n",
        "5a\n"},
       {"module t;\n  case (2)\n    2: begin : g\n      logic [7:0] y;\n"
        "      leaf u(@);\n" +
            kShow + "\n    end\n  endcase\nendmodule\n",
        "5a\n"},
       {"module t;\n  for (genvar i = 0; i < 2; i++) begin : g\n"
        "    logic [7:0] y;\n    leaf u(@);\n" +
            kShow + "\n  end\nendmodule\n",
        "5a\n5a\n"},
       {"module t;\n  if (1) begin : g\n    wire [7:0] y;\n    leaf u(@);\n" +
            kShow + "\n  end\nendmodule\n",
        "5a\n"},
       {"module t;\n  if (1) begin : g\n    logic [7:0] y [2];\n"
        "    pair u(@);\n    initial #2 $display(\"%h %h\", y[0], y[1]);\n"
        "  end\nendmodule\n",
        "12 34\n"},
       {"module t;\n  if (1) begin : g\n    wire [7:0] y [2];\n"
        "    pair u(@);\n    initial #2 $display(\"%h %h\", y[0], y[1]);\n"
        "  end\nendmodule\n",
        "12 34\n"},
       {"module t;\n  if (1) begin : g\n    wire [7:0] y;\n    both u(@);\n" +
            kShow + "\n  end\nendmodule\n",
        "29\n"},
       {"module t;\n  if (1) begin : g\n    logic [7:0] y = 8'h33;\n"
        "    share u(@);\n  end\nendmodule\n",
        "33\n"},
       {"module t;\n  for (genvar i = 1; i < 3; i++) begin : g\n"
        "    logic [7:0] y = 8'hA0 + i;\n    sink s(@);\n  end\nendmodule\n",
        "a1\na2\n"},
       {"module t;\n  for (genvar i = 1; i < 3; i++) begin : g\n"
        "    logic [7:0] y = 8'hA0 + i;\n    dsink s(@);\n  end\nendmodule\n",
        "a1\na2\n"}},
      {".y", ".*", ".y(y)"});
}

TEST(ImplicitConnectionInAGenerateBlock, ReachesTheNearestDeclaration) {
  ExpectConnectedRuns(
      {{"module t;\n  for (genvar i = 1; i < 3; i++) begin : g\n"
        "    logic [7:0] y = 8'hA0 + i;\n"
        "    if (1) begin : h\n      sink s(@);\n    end\n"
        "  end\nendmodule\n",
        "a1\na2\n"},
       {"module t;\n  if (1) begin : g\n    logic [7:0] y = 8'hA1;\n"
        "    if (1) begin\n      dsink s(@);\n    end\n"
        "  end\nendmodule\n",
        "a1\n"},
       {"module t;\n  logic [7:0] y = 8'h77;\n  if (1) begin : g\n"
        "    logic [7:0] y = 8'hA1;\n    if (1) begin : h\n"
        "      logic [7:0] y = 8'hB2;\n      sink s(@);\n    end\n"
        "  end\nendmodule\n",
        "b2\n"},
       {"module t;\n  logic [7:0] y = 8'h77;\n  if (1) begin : g\n"
        "    logic [7:0] y = 8'hA1;\n    if (1) begin : h\n"
        "      logic [7:0] y = 8'hB2;\n    end\n    sink s(@);\n"
        "  end\nendmodule\n",
        "a1\n"},
       {"module t;\n  logic [7:0] y = 8'h77;\n  if (1) begin : g\n"
        "    logic [7:0] y = 8'hA1;\n  end\n  sink s(@);\nendmodule\n",
        "77\n"},
       {"module t;\n  localparam logic [7:0] y = 8'h77;\n"
        "  if (1) begin : g\n    logic [7:0] y = 8'hA1;\n    sink s(@);\n"
        "  end\nendmodule\n",
        "a1\n"},
       {"module t;\n  if (1) begin : g\n    import p::y;\n    sink s(@);\n"
        "  end\nendmodule\n",
        "66\n"},
       {"module t;\n  logic [7:0] y = 8'h77;\n  if (1) begin : g\n"
        "    import p::y;\n    sink s(@);\n  end\nendmodule\n",
        "66\n"},
       {"module t;\n  if (1) begin : g\n    import p::y;\n"
        "    if (1) begin : h\n      dsink s(@);\n    end\n  end\nendmodule\n",
        "66\n"},
       {"module t;\n  if (1) begin : g\n    import p::z, p::y;\n    sink "
        "s(@);\n"
        "  end\nendmodule\n",
        "66\n"},
       {"module t;\n  logic [7:0] y = 8'h77;\n  if (1) begin : g\n"
        "    import q::y;\n    dsink s(@);\n  end\nendmodule\n",
        "44\n"}},
      {".y", ".*"});
}

TEST(ImplicitConnectionInAGenerateBlock, ReachesAnInterfaceInstance) {
  ExpectConnectedRuns(
      {{"module t;\n  if (1) begin : g\n    held y();\n    view u(@);\n"
        "  end\nendmodule\n",
        "3c\n"},
       {"module t;\n  held y();\n  if (1) begin : g\n    view u(@);\n"
        "  end\nendmodule\n",
        "3c\n"}},
      {".y", ".*", ".y(y)"});
}

TEST(ImplicitConnectionInAGenerateBlock,
     TakesNoDeclarationThatFollowsTheInstance) {
  ExpectConnectedRuns(
      {{"module t;\n  logic [7:0] y = 8'h77;\n  if (1) begin : g\n"
        "    sink s(@);\n    logic [7:0] y = 8'h33;\n  end\nendmodule\n",
        "77\n"},
       {"module m;\n  if (1) begin : g\n    logic [7:0] y = 8'h77;\n"
        "    if (1) begin : h\n      share s(@);\n"
        "      logic [7:0] y = 8'h33;\n    end\n  end\nendmodule\n"
        "module t;\n  m u();\nendmodule\n",
        "77\n"},
       {"module m;\n  wire [7:0] y;\n  if (1) begin : g\n    both s(@);\n"
        "    wire [7:0] y;\n  end\n  initial #2 $display(\"%h\", y);\n"
        "endmodule\nmodule t;\n  m u();\nendmodule\n",
        "29\n"},
       {"module t;\n  import p::y;\n  if (1) begin : g\n    sink s(@);\n"
        "    logic [7:0] y = 8'h33;\n  end\nendmodule\n",
        "66\n"},
       {"module t;\n  if (1) begin : g\n    import p::y;\n"
        "    if (1) begin : h\n      sink s(@);\n"
        "      logic [7:0] y = 8'h33;\n    end\n  end\nendmodule\n",
        "66\n"}},
      {".y", ".*"});
}

TEST(ImplicitConnectionInAGenerateBlock, AWildcardImportNeedsANamedPort) {
  const std::string kOnly =
      "module t;\n  if (1) begin : g\n    import p::*;\n    dsink s(@);\n"
      "  end\nendmodule\n";
  const std::string kBeside =
      "module t;\n  logic [7:0] y = 8'h77;\n  if (1) begin : g\n"
      "    import p::*;\n    dsink s(@);\n  end\nendmodule\n";
  const std::string kSecond =
      "package e;\nendpackage\nmodule t;\n  if (1) begin : g\n"
      "    import e::*;\n    import p::*;\n    dsink s(@);\n  end\nendmodule\n";
  ExpectConnectedRuns({{kOnly, "66\n"}, {kBeside, "66\n"}, {kSecond, "66\n"}},
                      {".y"});
  ExpectConnectedRuns({{kOnly, "11\n"}, {kBeside, "77\n"}}, {".*"});
}

TEST(ImplicitConnectionInAGenerateBlock, ASiblingsDeclarationLeavesTheDefault) {
  ExpectConnectedRuns(
      {{"module t;\n  if (1) begin : g\n    logic [7:0] y = 8'h33;\n  end\n"
        "  if (1) begin : h\n    dsink s(@);\n  end\nendmodule\n",
        "11\n"}},
      {".*"});
}

TEST(ImplicitConnectionToAConstant, TakesTheConstantsValue) {
  ExpectConnectedRuns(
      {{"module t;\n  localparam logic [7:0] y = 8'h44;\n  sink s(@);\n"
        "endmodule\n",
        "44\n"},
       {"module t;\n  localparam y = 8'h44;\n  dsink s(@);\nendmodule\n",
        "44\n"},
       {"module m #(parameter [7:0] y = 8'h44);\n  dsink s(@);\nendmodule\n"
        "module t;\n  m #(8'h45) u();\nendmodule\n",
        "45\n"},
       {"module t;\n  if (1) begin : g\n    localparam [7:0] y = 8'h46;\n"
        "    dsink s(@);\n  end\nendmodule\n",
        "46\n"},
       {"module t;\n  logic [7:0] y = 8'h77;\n  if (1) begin : g\n"
        "    localparam [7:0] y = 8'h46;\n    dsink s(@);\n  end\nendmodule\n",
        "46\n"},
       {"module t;\n  genvar y;\n  for (y = 1; y < 3; y++) begin : g\n"
        "    count c(@);\n  end\nendmodule\n",
        "1\n2\n"},
       {"module t;\n  localparam [7:0] y = 8'h47;\n  if (1) begin : g\n"
        "    dsink s(@);\n  end\nendmodule\n",
        "47\n"},
       {"module t;\n  localparam real y = 1.5;\n  real_sink s(@);\n"
        "endmodule\n",
        "1.5\n"},
       {"module t;\n  localparam y = 1.5;\n  real_sink s(@);\nendmodule\n",
        "1.5\n"},
       {"module t;\n  localparam y = shortreal'(1.5);\n  short_sink s(@);\n"
        "endmodule\n",
        "1.5\n"},
       {"module t;\n  localparam string y = \"ab\";\n  text_sink s(@);\n"
        "endmodule\n",
        "ab\n"}},
      {".y", ".*", ".y(y)"});
}

TEST(ImplicitConnectionToAConstant, TakesTheValueOfAnImportedConstant) {
  ExpectConnectedRuns(
      {{"module t;\n  import q::y;\n  dsink s(@);\nendmodule\n", "44\n"},
       {"module t;\n  if (1) begin : g\n    import q::y;\n    dsink s(@);\n"
        "  end\nendmodule\n",
        "44\n"}},
      {".y", ".*"});
  ExpectConnectedRuns(
      {{"module t;\n  import q::c;\n  enum_sink s(@);\nendmodule\n", "55\n"}},
      {".c", ".*"});
  ExpectConnectedRuns(
      {{"module t;\n  import q::*;\n  dsink s(@);\nendmodule\n", "44\n"}},
      {".y"});
}

TEST(ImplicitNamedConnectionRun, DISABLED_AnArrayOfASignedTypeIsConnected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef logic signed [7:0] octet;
module c(input var octet [1:0] n);
  initial #1 $display("%0d %b", n, n < 0);
endmodule
module t;
  octet [1:0] n = '1;
  c u(.n);
endmodule
)",
                       f),
            "65535 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitNamedConnectionRun, ARealSignalOfThePortsTypeIsConnected) {
  SimFixture f;
  EXPECT_EQ(
      RunCaptureAllTops(
          R"(module c(input var real a, input var shortreal b, input var realtime d, input var real e);
  initial #1 $display("%.1f %.1f %.1f %.1f", a, b, d, e);
endmodule
module t;
  real a = 2.5;
  shortreal b = 1.5;
  real d = 3.5;
  localparam real e = 4.5;
  c u(.*);
  c v(.a, .b, .d, .e);
endmodule
module s;
  realtime a = 2.5;
  localparam shortreal b = 1.5;
  localparam realtime d = 3.5;
  parameter e = 4.5;
  c u(.*);
endmodule
)",
          f),
      "2.5 1.5 3.5 4.5\n2.5 1.5 3.5 4.5\n2.5 1.5 3.5 4.5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitNamedConnectionRun, APortIsConnectedByTheStatesItsBodyDeclares) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module c(n, k);
  input [31:0] n;
  input [7:0] k;
  bit [31:0] n;
  wire logic [7:0] k;
  initial #1 $display("%0d %0d", n, k);
endmodule
module t;
  bit [31:0] n = 5;
  logic [7:0] k = 6;
  c u(.n, .k);
  c v(.*);
endmodule
)",
                       f),
            "5 6\n5 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
