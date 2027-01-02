#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>
#include <utility>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     ScalarConnectionReplicatedToAllInstances) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child(input [7:0] i, output [7:0] o);\n"
      "  assign o = i;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] x = 8'hAB;\n"
      "  logic [7:0] y0, y1;\n"
      "  child c[1:0](.i(x), .o({y1, y0}));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* v0 = f.ctx.FindVariable("y0");
  auto* v1 = f.ctx.FindVariable("y1");
  ASSERT_NE(v0, nullptr);
  ASSERT_NE(v1, nullptr);
  EXPECT_EQ(v0->value.ToUint64(), 0xABu);
  EXPECT_EQ(v1->value.ToUint64(), 0xABu);
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     UnpackedArrayConnectionMapsElementsToInstances) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child(input [7:0] i, output [7:0] o);\n"
      "  assign o = i + 1;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] arr [2];\n"
      "  logic [7:0] out [2];\n"
      "  initial begin\n"
      "    arr[0] = 8'h10;\n"
      "    arr[1] = 8'h20;\n"
      "  end\n"
      "  child c[1:0](.i(arr), .o(out));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* v0 = f.ctx.FindVariable("out[0]");
  auto* v1 = f.ctx.FindVariable("out[1]");
  ASSERT_NE(v0, nullptr);
  ASSERT_NE(v1, nullptr);
  EXPECT_EQ(v0->value.ToUint64(), 0x11u);
  EXPECT_EQ(v1->value.ToUint64(), 0x21u);
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     PackedArrayConnectionPartSelectsAcrossInstances) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input [7:0] i, output [7:0] o);\n"
      "  assign o = i;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [15:0] bus = 16'hCAFE;\n"
      "  logic [15:0] result;\n"
      "  child c[1:0](.i(bus), .o(result));\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xCAFEu);
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     InstanceArrayGivesEachInstanceItsBitsOfAVectorNet) {
  SimFixture f;
  auto out = RunCapture(
      "module xcell (output y, input a, b);\n"
      "  xor g (y, a, b);\n"
      "endmodule\n"
      "module top;\n"
      "  wire [3:0] y;\n"
      "  logic [3:0] a = 4'b1100, b = 4'b1010;\n"
      "  xcell c[3:0] (y, a, b);\n"
      "  initial #1 $display(\"y=%b\", y);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "y=0110\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     UnpackedConnectionMatchesLeftIndexToLeftIndex) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module leaf(input logic a, output logic y);\n"
                 "  assign y = ~a;\n"
                 "endmodule\n"
                 "module top;\n"
                 "  logic ins[0:3] = '{1'b1, 1'b1, 1'b0, 1'b0};\n"
                 "  logic outs[0:3];\n"
                 "  logic tri3[3] = '{1'b0, 1'b1, 1'b1};\n"
                 "  logic y3[3];\n"
                 "  leaf u[3:0](.a(ins), .y(outs));\n"
                 "  leaf k[3](.a(tri3), .y(y3));\n"
                 "  initial #1 $display(\"%b%b%b%b %b%b%b%b %b%b%b %b%b%b\",\n"
                 "      u[3].a, u[2].a, u[1].a, u[0].a,\n"
                 "      outs[0], outs[1], outs[2], outs[3],\n"
                 "      k[0].a, k[1].a, k[2].a, y3[0], y3[1], y3[2]);\n"
                 "endmodule\n",
                 f),
      "1100 0011 011 100\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     UnpackedArrayPortReadsEachElementOfItsConnection) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(input var int i[3], input logic [3:0] "
                       "l[2]);\n"
                       "  initial #1 $display(\"child i %0d %0d %0d l %0d "
                       "%0d\", i[0], i[1], i[2], l[0], l[1]);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  int one[3] = '{5, 6, 7};\n"
                       "  logic [3:0] lv[2] = '{9, 10};\n"
                       "  child s(one, lv);\n"
                       "  initial #2 $display(\"s.i %0d\", s.i[1]);\n"
                       "endmodule\n",
                       f),
            "child i 5 6 7 l 9 10\ns.i 6\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     UnpackedArrayPortsConnectLeftIndexToLeftIndex) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module src(output int o[0:2], input logic [7:0] "
                       "d[2:0]);\n"
                       "  assign o[0] = 10;\n"
                       "  assign o[1] = 20;\n"
                       "  assign o[2] = d[2] + d[0];\n"
                       "endmodule\n"
                       "module child(output logic o, input var int i[3]);\n"
                       "  assign o = (i[0] + i[1] + i[2]) > 10;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  int res[3:1];\n"
                       "  logic [7:0] dv[0:2] = '{1, 2, 3};\n"
                       "  int arr[3][3];\n"
                       "  wire oo[3];\n"
                       "  src u(.o(res), .d(dv));\n"
                       "  child c[3](oo, arr);\n"
                       "  initial begin\n"
                       "    arr = '{'{4, 5, 6}, '{1, 2, 3}, '{9, 9, 1}};\n"
                       "    #1 $display(\"%0d %0d %0d o %b%b%b\", res[3], "
                       "res[2], res[1], oo[0], oo[1], oo[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "10 20 4 o 101\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     InoutArrayPortIsItsNetArrayElementByElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module io(inout wire [3:0] b[2]);\n"
                       "  assign b[1] = 4'h7;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  wire [3:0] bus[2];\n"
                       "  assign bus[0] = 4'h3;\n"
                       "  io u(bus);\n"
                       "  initial #1 $display(\"%h %h %h %h\", bus[0], bus[1], "
                       "u.b[0], u.b[1]);\n"
                       "endmodule\n",
                       f),
            "3 7 3 7\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     RefArrayPortWithANegativeBoundIsItsArrayElementByElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(ref logic [7:0] p [-1:0]);\n"
                       "  initial p[-1] = 8'h5a;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic [7:0] a [-1:0];\n"
                       "  child u(a);\n"
                       "  initial begin\n"
                       "    a[0] = 8'h3c;\n"
                       "    #1 $display(\"%h %h %h %h\", a[-1], a[0], "
                       "u.p[-1], u.p[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5a 3c 5a 3c\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     InputAndOutputArrayPortsWithANegativeBoundConnectElementByElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(input logic [7:0] p [-1:0],\n"
                       "             output logic [7:0] q [-1:0]);\n"
                       "  assign q[-1] = p[-1] + 8'h1;\n"
                       "  assign q[0] = p[0] + 8'h2;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic [7:0] a [-1:0];\n"
                       "  logic [7:0] b [-1:0];\n"
                       "  child u(a, b);\n"
                       "  initial begin\n"
                       "    a[-1] = 8'h10;\n"
                       "    a[0] = 8'h20;\n"
                       "    #1 $display(\"%h %h %h %h\", u.p[-1], u.p[0], "
                       "b[-1], b[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "10 20 11 22\n");
}

TEST(UnpackedArraySimulation, ElementsReadWithTheirDeclaredSignedness) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [3:0] a[2], d[2];\n"
                       "  assign a[0] = 4'sd9;\n"
                       "  initial begin\n"
                       "    automatic int c[2];\n"
                       "    d[0] = 4'sd9;\n"
                       "    c[1] = -9;\n"
                       "    #1 $display(\"%0d %0d %0d\", a[0], d[0], c[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "9 9 -9\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     AnInterfaceArrayPortTakesAnInterfaceInstanceArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc; logic [1:0] a; endinterface\n"
                       "module user(ifc p[1:2]);\n"
                       "  initial #1 $display(\"%0d %0d\", p[1].a, p[2].a);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  ifc ia[3:2]();\n"
                       "  initial begin ia[3].a = 3; ia[2].a = 1; end\n"
                       "  user u(ia);\n"
                       "endmodule\n",
                       f),
            "3 1\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     AnInterfaceArrayPortTakesTheArrayItNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface ifc; logic [1:0] a; endinterface\n"
          "module user(ifc p[2]);\n"
          "  initial #1 $display(\"%0d %0d\", p[0].a, p[1].a);\n"
          "endmodule\n"
          "module top;\n"
          "  ifc other[2]();\n"
          "  ifc ia[2]();\n"
          "  initial begin\n"
          "    ia[0].a = 1; ia[1].a = 2; other[0].a = 3; other[1].a = 3;\n"
          "  end\n"
          "  user u(ia);\n"
          "endmodule\n",
          f),
      "1 2\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     ATwoDimensionalArrayOfInstancesConnectsEveryElement) {
  SimFixture f;
  auto out = RunCapture(
      "module pass (output o, input i);\n"
      "  assign o = i;\n"
      "endmodule\n"
      "module top;\n"
      "  wire [5:0] out;\n"
      "  logic ins [0:1][0:2];\n"
      "  pass c[1:0][2:0] (.o(out), .i(ins));\n"
      "  initial begin\n"
      "    ins[0][0] = 1; ins[0][1] = 1; ins[0][2] = 0;\n"
      "    ins[1][0] = 1; ins[1][1] = 0; ins[1][2] = 0;\n"
      "    #1 $display(\"out=%b\", out);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "out=110100\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     AConcatenationSplitsAndAValueOfOnePortsTypeRepeats) {
  SimFixture f;
  auto out = RunCapture(
      "module child(input [3:0] i, output [3:0] o); assign o = i; endmodule\n"
      "module name(input var string s);\n"
      "  initial #1 $write(\"%s \", s);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [5:0] a = 6'h25;\n"
      "  logic [1:0] b = 2'b10, c = 2'b01, d = 2'b10;\n"
      "  string s = \"hi\";\n"
      "  wire [7:0] y, z, q;\n"
      "  child u[1:0](.i({a, b}), .o(y));\n"
      "  child v[1:0](.i({c, d}), .o(z));\n"
      "  child w[1:0](.i({a, b}), .o());\n"
      "  child x[1:0](.i({a[1:0], b}), .o(q));\n"
      "  name n[1:0](.s(s));\n"
      "  initial #2 $display(\"%h %h %h\", y, z, q);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "hi hi 96 66 66\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     AnInterfaceArrayPortRefusesEachOtherConnection) {
  SimFixture f;
  RunCapture(
      "interface ifc; logic [1:0] a; endinterface\n"
      "module user(ifc p[2]); endmodule\n"
      "module top;\n"
      "  logic x;\n"
      "  ifc ia[3]();\n"
      "  user u1(.p());\n"
      "  user u2(.p(x + 1));\n"
      "  user u3(.p(ia));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' of module 'user' cannot be "
                            "left unconnected",
                            6, "23.3.3.4"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' must be connected to an "
                            "interface instance or interface port",
                            7, "23.3.3.4"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' requires a matching "
                            "unpacked array connection",
                            7, "23.3.3.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' dimension 0 has size 2 "
                            "but connection has size 3",
                            8, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     AnInterfaceArrayPortThatDescendsTakesAnAscendingArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc; int a; endinterface\n"
                       "module user(ifc p[2:1]);\n"
                       "  initial #1 $display(\"%0d %0d\", p[2].a, p[1].a);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  ifc ia[2]();\n"
                       "  initial begin ia[0].a = 1; ia[1].a = 2; end\n"
                       "  user u(ia);\n"
                       "endmodule\n",
                       f),
            "1 2\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     AnArrayPortTakesASliceARowADynamicArrayAndAQueue) {
  SimFixture f;
  auto out = RunCapture(
      "module child(input var int i[2]); endmodule\n"
      "module top;\n"
      "  int a[4] = '{5, 6, 7, 8};\n"
      "  int m[2][1:0] = '{'{1, 2}, '{3, 4}};\n"
      "  int d[] = '{9, 10};\n"
      "  int q[$] = '{11, 12};\n"
      "  child u1(a[1:2]);\n"
      "  child u2(m[1]);\n"
      "  child u3(d);\n"
      "  child u4(q);\n"
      "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\",\n"
      "      u1.i[0], u1.i[1], u2.i[0], u2.i[1],\n"
      "      u3.i[0], u3.i[1], u4.i[0], u4.i[1]);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "6 7 3 4 9 10 11 12\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     AnArrayPortRefusesAnElementOfATwoDimensionalArray) {
  SimFixture f;
  RunCapture(
      "module child(input var int i[2]); endmodule\n"
      "module top;\n"
      "  int m[2][3];\n"
      "  child u(m[0][0]);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'i' has 1 unpacked "
                            "dimension(s) but connection has 0",
                            4, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     AConcatenationOfOtherWidthsThanThePortIsCutIntoParts) {
  SimFixture f;
  auto out = RunCapture(
      "module bit1(input i, output o); assign o = i; endmodule\n"
      "module bit2(input [1:0] i, output [1:0] o); assign o = i; endmodule\n"
      "module top;\n"
      "  logic [1:0] a = 2'b10, b = 2'b01;\n"
      "  logic [2:0] c = 3'b101;\n"
      "  logic d = 1'b0;\n"
      "  wire [3:0] y, z;\n"
      "  bit1 u[3:0](.i({a, b}), .o(y));\n"
      "  bit2 v[1:0](.i({c, d}), .o(z));\n"
      "  initial #1 $display(\"%h %h\", y, z);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "9 a\n");
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     EachInstanceOfAnArrayFillsItsQueueFromItsOwnElement) {
  constexpr std::pair<std::string_view, std::string_view> kSources[] = {
      {"  int x [2][3] = '{'{1, 2, 3}, '{4, 5, 6}};\n", "313 346\n"},
      {"  int x [2][$];\n"
       "  initial begin\n"
       "    x[0].push_back(5); x[1].push_back(6); x[1].push_back(7);\n"
       "  end\n",
       "155 267\n"}};
  for (const auto& [kArray, kShown] : kSources) {
    const std::string kSource = std::format(
        "module child(input var int p [$], output int s);\n"
        "  initial #1 s = p.size() * 100 + p[0] * 10 + p[$];\n"
        "endmodule\n"
        "module t;\n{}"
        "  int s [2];\n"
        "  child c [2](x, s);\n"
        "  initial #2 $display(\"%0d %0d\", s[0], s[1]);\n"
        "endmodule\n",
        kArray);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), kShown);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

struct GenerateBlock {
  std::string_view opens;
  std::string_view closes;
};

constexpr GenerateBlock kGenerateBlocks[] = {
    {.opens = "  if (1) begin : g\n", .closes = "  end\n"},
    {.opens = "  if (1) begin\n", .closes = "  end\n"},
    {.opens = "  for (genvar i = 1; i < 2; i++) begin : g\n",
     .closes = "  end\n"},
    {.opens = "  case (2) 2: begin : g\n", .closes = "  end endcase\n"},
    {.opens = "  if (1) begin : o if (1) begin : g\n",
     .closes = "  end end\n"}};

struct ConnectedArray {
  std::string_view port;
  std::string_view inside;
  std::string_view array;
  std::string_view connection;
  std::string_view beside;
};

constexpr std::string_view kShowPort =
    "  initial #1 $display(\"%0d %0d\", v[0], v[1]);\n";
constexpr std::string_view kShowArray =
    "  initial #1 $display(\"%0d %0d\", x[0], x[1]);\n";
constexpr std::string_view kWritePort =
    "  initial begin v[0] = 1; v[1] = 2; end\n";

constexpr ConnectedArray kConnectedArrays[] = {
    {.port = "input logic [3:0] v [2]",
     .inside = kShowPort,
     .array = "  logic [3:0] x [2] = '{1, 2};\n",
     .connection = "x",
     .beside = ""},
    {.port = "input var int v [2]",
     .inside = kShowPort,
     .array = "  int x [2] = '{1, 2};\n",
     .connection = "x",
     .beside = ""},
    {.port = "output logic [3:0] v [2]",
     .inside = kWritePort,
     .array = "  logic [3:0] x [2];\n",
     .connection = "x",
     .beside = kShowArray},
    {.port = "ref int v [2]",
     .inside = kWritePort,
     .array = "  int x [2];\n",
     .connection = "x",
     .beside = kShowArray},
    {.port = "ref int v [$]",
     .inside = "  initial v = '{1, 2};\n",
     .array = "  int x [$];\n",
     .connection = "x",
     .beside = kShowArray},
    {.port = "input var int v []",
     .inside = kShowPort,
     .array = "  int x [] = '{1, 2};\n",
     .connection = "x",
     .beside = ""},
    {.port = "input var int v [int]",
     .inside = kShowPort,
     .array = "  int x [int] = '{0: 1, 1: 2};\n",
     .connection = "x",
     .beside = ""},
    {.port = "input var int v [2]",
     .inside = kShowPort,
     .array = "  int x [2][2] = '{'{3, 4}, '{1, 2}};\n",
     .connection = "x[1]",
     .beside = ""},
    {.port = "input var int v [2]",
     .inside = kShowPort,
     .array = "  int x [4] = '{3, 1, 2, 4};\n",
     .connection = "x[1:2]",
     .beside = ""}};

TEST(GenerateBlockArrayPort, HoldsTheModulesArrayAndTheBlocksOwn) {
  for (const GenerateBlock& block : kGenerateBlocks) {
    for (const ConnectedArray& way : kConnectedArrays) {
      for (bool own : {false, true}) {
        const std::string kSource = std::format(
            "module child({});\n{}endmodule\n"
            "module t;\n{}{}{}  child u({});\n{}{}endmodule\n",
            way.port, way.inside, own ? "" : way.array, block.opens,
            own ? way.array : "", way.connection, way.beside, block.closes);
        SCOPED_TRACE(kSource);
        SimFixture f;
        EXPECT_EQ(RunCapture(kSource, f), "1 2\n");
        EXPECT_FALSE(f.diag.HasErrors());
      }
    }
  }
}

TEST(GenerateBlockArrayPort, TakesTheRowItsGenvarSelects) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(input var int v [2], output int s);\n"
                       "  assign s = v[0] * 10 + v[1];\n"
                       "endmodule\n"
                       "module t;\n"
                       "  int x [2][2] = '{'{1, 2}, '{3, 4}};\n"
                       "  for (genvar i = 0; i < 2; i++) begin : g\n"
                       "    int s;\n"
                       "    child u(x[i], s);\n"
                       "    initial #(i + 1) $display(\"%0d\", s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "12\n34\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(GenerateBlockArrayPort, TheBlocksArrayHidesTheModulesWithinItAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module two(input var int v [2], output int s);\n"
                       "  assign s = v[0] * 10 + v[1];\n"
                       "endmodule\n"
                       "module three(input var int v [3], output int s);\n"
                       "  assign s = v[0] * 100 + v[1] * 10 + v[2];\n"
                       "endmodule\n"
                       "module t;\n"
                       "  int x [2] = '{1, 2};\n"
                       "  int r, s, w;\n"
                       "  if (1) begin : a\n"
                       "    int x [3] = '{4, 5, 6};\n"
                       "    three u(x, r);\n"
                       "  end\n"
                       "  if (1) begin : b\n"
                       "    two u(x, s);\n"
                       "  end\n"
                       "  two u(x, w);\n"
                       "  initial #1 $display(\"%0d %0d %0d\", r, s, w);\n"
                       "endmodule\n",
                       f),
            "456 12 12\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(GenerateBlockArrayPort, AnArrayOfInstancesTakesOneElementEach) {
  constexpr std::string_view kArrays = "  int x [2] = '{1, 2};\n  int y [2];\n";
  for (const GenerateBlock& block : kGenerateBlocks) {
    for (bool own : {false, true}) {
      const std::string kSource = std::format(
          "module child(input var int i, output int o);\n"
          "  assign o = i + 1;\nendmodule\n"
          "module t;\n{}{}{}  child u [2](x, y);\n"
          "  initial #1 $display(\"%0d %0d\", y[0], y[1]);\n{}endmodule\n",
          own ? "" : kArrays, block.opens, own ? kArrays : "", block.closes);
      SCOPED_TRACE(kSource);
      SimFixture f;
      EXPECT_EQ(RunCapture(kSource, f), "2 3\n");
      EXPECT_FALSE(f.diag.HasErrors());
    }
  }
}

TEST(UnpackedArrayPortsAndArraysOfInstancesSimulation,
     EachInstanceTakesThePartItsPortExpressionHolds) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(input .I(a[1]), output .O(b[0]));\n"
                       "  logic [7:0] a [2], b [2];\n"
                       "  assign b[0] = a[1] + 1;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  wire [15:0] i = 16'hA5C3;\n"
                       "  wire [15:0] o;\n"
                       "  child u [2](.I(i), .O(o));\n"
                       "  initial #1 $display(\"%h %h %h\", o, u[0].a[1],\n"
                       "                      u[1].a[1]);\n"
                       "endmodule\n",
                       f),
            "a6c4 a5 c3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kThroughInterfaceArrays =
    "interface ifc; int a; endinterface\n"
    "module wr #(int B)(ifc p[2]);\n"
    "  initial begin p[0].a = B + 1; p[1].a = B + 2; end\nendmodule\n"
    "module rd #(int B)(ifc p[2]);\n"
    "  initial #B $display(\"%0d %0d\", p[0].a, p[1].a);\nendmodule\n";

struct InterfaceArrayRun {
  std::string_view body;
  std::string_view shown;
};

constexpr InterfaceArrayRun kInterfaceArrayRuns[] = {
    {.body = "  ifc ia[2]();\n  wr #(10) w(ia);\n  rd #(10) r(ia);\n"
             "  if (1) begin : g\n    ifc ia[2]();\n    wr #(20) w(ia);\n"
             "    rd #(20) r(ia);\n  end\n"
             "  for (genvar k = 3; k < 5; k++) begin : h\n    ifc ia[2]();\n"
             "    wr #(10 * k) w(ia);\n    rd #(10 * k) r(ia);\n  end\n",
     .shown = "11 12\n21 22\n31 32\n41 42\n"},
    {.body = "  ifc ia[2]();\n  if (1) begin : g\n    ifc ia[2]();\n"
             "    initial begin ia[0].a = 7; ia[1].a = 8; end\n"
             "    initial #30 $display(\"%0d %0d\", ia[0].a, ia[1].a);\n"
             "  end\n  if (1) begin : h\n    wr #(10) w(ia);\n"
             "    rd #(10) r(ia);\n  end\n"
             "  initial #20 $display(\"%0d %0d\", ia[0].a, ia[1].a);\n",
     .shown = "11 12\n11 12\n7 8\n"},
    {.body = "  ifc ia[2]();\n  wr #(10) w(ia);\n  rd #(10) r(ia);\n"
             "  module inner;\n    ifc ia[2]();\n    wr #(20) w(ia);\n"
             "    rd #(20) r(ia);\n    module inmost;\n      ifc ia[2]();\n"
             "      wr #(30) w(ia);\n      rd #(30) r(ia);\n"
             "    endmodule\n    inmost j();\n  endmodule\n  inner i();\n",
     .shown = "11 12\n21 22\n31 32\n"},
    {.body = "  if (1) begin : g\n    ifc ia[2]();\n"
             "    if (1) begin : h\n      wr #(10) w(ia);\n"
             "      rd #(10) r(ia);\n    end\n"
             "    initial #20 $display(\"%0d %0d\", ia[0].a, ia[1].a);\n"
             "  end\n",
     .shown = "11 12\n11 12\n"},
    {.body = "  if (1) begin : g\n    ifc ia[3:2]();\n    wr #(10) w(ia);\n"
             "    rd #(10) r(ia);\n"
             "    initial #20 $display(\"%0d %0d\", ia[3].a, ia[2].a);\n"
             "  end\n",
     .shown = "11 12\n11 12\n"}};

TEST(InterfaceArrayPort, ReadsAndWritesTheArrayItsNameFinds) {
  for (const InterfaceArrayRun& run : kInterfaceArrayRuns) {
    const std::string kSource = std::format("{}module t;\n{}endmodule\n",
                                            kThroughInterfaceArrays, run.body);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), run.shown);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(InterfaceArrayPort, OfTwoDimensionsTakesEachElementFromItsPlace) {
  for (const auto& [kOpens, kCloses] :
       {std::pair<std::string_view, std::string_view>{"", ""},
        {"  if (1) begin : g\n", "  end\n"}}) {
    const std::string kSource = std::format(
        "interface ifc; int a; endinterface\n"
        "module user(ifc p[0:1][3:1]);\n"
        "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d\", p[0][3].a,\n"
        "      p[0][2].a, p[0][1].a, p[1][3].a, p[1][2].a, p[1][1].a);\n"
        "endmodule\n"
        "module t;\n{}  ifc ia[2:1][3]();\n"
        "  initial begin\n"
        "    ia[2][0].a = 1; ia[2][1].a = 2; ia[2][2].a = 3;\n"
        "    ia[1][0].a = 4; ia[1][1].a = 5; ia[1][2].a = 6;\n"
        "  end\n"
        "  user u(ia);\n{}endmodule\n",
        kOpens, kCloses);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1 2 3 4 5 6\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(InterfaceArrayPort, OfAnotherShapeIsReportedWhateverItsDimensions) {
  SimFixture f;
  RunCapture(
      "interface ifc; int a; endinterface\n"
      "module user(ifc p[2][3]); endmodule\n"
      "module t;\n"
      "  ifc ia[2]();\n"
      "  ifc ib[2][4]();\n"
      "  user u(ia);\n"
      "  user v(ib);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' has 2 unpacked "
                            "dimension(s) but connection has 1",
                            6, "23.3.3.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' dimension 1 has size 3 "
                            "but connection has size 4",
                            7, "23.3.3.5"));
}

TEST(DriversBehindAnArrayOfPorts, ThoseOfEachElementStayApart) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(interface bus;
  wire o;
endinterface
module mid(bus b[2]);
  assign b[0].o = 1;
  assign b[0].o = 0;
  assign b[1].o = 1;
  initial #1 $display("%b %b %b %b", t.i[3].o, t.i[2].o, t.j[0].o, t.j[1].o);
endmodule
module top(bus b[2]);
  assign b[0].o = 0;
  assign b[1].o = 1;
endmodule
module t;
  bus i[3:2]();
  bus j[2]();
  mid m(i);
  top n(j);
endmodule
)",
                       f),
            "x 1 0 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NetArrayAcrossInstances, EachInstanceDrivesItsElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module child(input wire [7:0] i);
endmodule
module t;
  wire [7:0] a [4];
  assign a[0] = 1, a[1] = 2, a[2] = 3, a[3] = 4;
  child c[4](.i(a));
  initial #1 $display("%h %h %h %h", c[0].i, c[1].i, c[2].i, c[3].i);
endmodule
)",
                       f),
            "01 02 03 04\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NetArrayAcrossInstances, DISABLED_ARowOfAnInterfaceArrayIsJoined) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(interface ifc;
  int a;
  modport mp(input a);
endinterface
module user(ifc p[2]);
  initial #1 $display("%0d %0d", p[0].a, p[1].a);
endmodule
module t;
  ifc ia[2][2]();
  initial begin
    ia[0][0].a = 3;
    ia[0][1].a = 4;
    ia[1][0].a = 1;
    ia[1][1].a = 2;
  end
  user u(ia[1]);
endmodule
)",
                       f),
            "1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
