#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(StreamingDynamicDataSim, PackWithSlicesSelectedElements) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] arr[4];\n"
      "  logic [15:0] result;\n"
      "  initial begin\n"
      "    arr[0] = 8'hAA;\n"
      "    arr[1] = 8'hBB;\n"
      "    arr[2] = 8'hCC;\n"
      "    arr[3] = 8'hDD;\n"
      "    result = {>> byte {arr with [0 +: 2]}};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAABBu);
}

TEST(StreamingDynamicDataSim, PackWithFixedRangeSelectsSubset) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] arr[4];\n"
      "  logic [15:0] result;\n"
      "  initial begin\n"
      "    arr[0] = 8'hAA;\n"
      "    arr[1] = 8'hBB;\n"
      "    arr[2] = 8'hCC;\n"
      "    arr[3] = 8'hDD;\n"
      "    result = {>> byte {arr with [1:2]}};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xBBCCu);
}

TEST(StreamingDynamicDataSim, PackWithSimpleIndexSelectsSingleElement) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] arr[4];\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    arr[0] = 8'hAA;\n"
      "    arr[1] = 8'hBB;\n"
      "    arr[2] = 8'hCC;\n"
      "    arr[3] = 8'hDD;\n"
      "    result = {>> byte {arr with [2]}};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xCCu);
}

TEST(StreamingDynamicDataSim, UnpackPartialRangeKeepsRemainder) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] arr[4];\n"
      "  initial begin\n"
      "    arr[0] = 8'h11;\n"
      "    arr[1] = 8'h22;\n"
      "    arr[2] = 8'h33;\n"
      "    arr[3] = 8'h44;\n"
      "    {>> byte {arr with [0 +: 2]}} = 16'hAABB;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("arr[0]")->value.ToUint64(), 0xAAu);
  EXPECT_EQ(f.ctx.FindVariable("arr[1]")->value.ToUint64(), 0xBBu);
  EXPECT_EQ(f.ctx.FindVariable("arr[2]")->value.ToUint64(), 0x33u);
  EXPECT_EQ(f.ctx.FindVariable("arr[3]")->value.ToUint64(), 0x44u);
}

TEST(StreamingDynamicDataSim, UnpackFixedRangeModifiesOnlySpecified) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] arr[4];\n"
      "  initial begin\n"
      "    arr[0] = 8'h11;\n"
      "    arr[1] = 8'h22;\n"
      "    arr[2] = 8'h33;\n"
      "    arr[3] = 8'h44;\n"
      "    {>> byte {arr with [1:2]}} = 16'hEEFF;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("arr[0]")->value.ToUint64(), 0x11u);
  EXPECT_EQ(f.ctx.FindVariable("arr[1]")->value.ToUint64(), 0xEEu);
  EXPECT_EQ(f.ctx.FindVariable("arr[2]")->value.ToUint64(), 0xFFu);
  EXPECT_EQ(f.ctx.FindVariable("arr[3]")->value.ToUint64(), 0x44u);
}

TEST(StreamingDynamicDataSim, UnpackOutOfRangeOnFixedArrayErrors) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] arr[4];\n"
      "  initial begin\n"
      "    {>> byte {arr with [0 +: 8]}} = 64'hDEADBEEFCAFEBABE;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "streaming unpack with-range exceeds fixed array bounds", 4,
                    "11.4.14.4"));
}

TEST(StreamingDynamicDataSim, UnpackResizesDynamicArray) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  byte q[$];\n"
      "  initial begin\n"
      "    {<< byte {q with [0 +: 3]}} = 24'hAABBCC;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* q = f.ctx.FindQueue("q");
  if (q) {
    EXPECT_EQ(q->elements.size(), 3u);
  }
}

TEST(StreamingDynamicDataSim, GreedyUnpackFirstDynamicGetsAllData) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  byte q[$];\n"
      "  logic [7:0] trailer;\n"
      "  initial begin\n"
      "    {>> byte {q, trailer}} = 32'hAABBCCDD;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* q = f.ctx.FindQueue("q");
  auto* t = f.ctx.FindVariable("trailer");
  if (q && t) {
    EXPECT_EQ(q->elements.size(), 3u);
    EXPECT_EQ(t->value.ToUint64(), 0xDDu);
  }
}

TEST(StreamingDynamicDataSim, GreedyUnpackRemainingDynamicLeftEmpty) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  byte q1[$];\n"
      "  byte q2[$];\n"
      "  initial begin\n"
      "    {>> byte {q1, q2}} = 24'hAABBCC;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* q1 = f.ctx.FindQueue("q1");
  auto* q2 = f.ctx.FindQueue("q2");
  if (q1 && q2) {
    EXPECT_EQ(q1->elements.size(), 3u);
    EXPECT_EQ(q2->elements.size(), 0u);
  }
}

TEST(StreamingDynamicDataSim, WithExprReferencesEarlierUnpackedData) {
  SimFixture f;
  auto* vlen = RunAndFindVar(
      "module t;\n"
      "  int len;\n"
      "  logic [7:0] payload[8];\n"
      "  initial begin\n"
      "    {>> {len, payload with [0 +: len]}} = {32'd3, 24'hAABBCC};\n"
      "  end\n"
      "endmodule\n",
      f, "len");
  ASSERT_NE(vlen, nullptr);
  EXPECT_EQ(vlen->value.ToUint64(), 3u);
  EXPECT_EQ(f.ctx.FindVariable("payload[0]")->value.ToUint64(), 0xAAu);
  EXPECT_EQ(f.ctx.FindVariable("payload[1]")->value.ToUint64(), 0xBBu);
  EXPECT_EQ(f.ctx.FindVariable("payload[2]")->value.ToUint64(), 0xCCu);
}

TEST(StreamingDynamicDataSim, PackWithMinusPartSelectSelectsTrailingElements) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] arr[4];\n"
      "  logic [15:0] result;\n"
      "  initial begin\n"
      "    arr[0] = 8'hAA;\n"
      "    arr[1] = 8'hBB;\n"
      "    arr[2] = 8'hCC;\n"
      "    arr[3] = 8'hDD;\n"
      "    result = {>> byte {arr with [3 -: 2]}};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xCCDDu);
}

TEST(StreamingDynamicDataSim, PackWithRangeLargerThanArrayUsesDefault) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] arr[2];\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    arr[0] = 8'hAA;\n"
      "    arr[1] = 8'hBB;\n"
      "    result = {>> byte {arr with [0 +: 4]}};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* var = f.ctx.FindVariable("result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAABB0000u);
}

TEST(StreamingDynamicDataSim, WithRangeUsesPreviousValueOfLaterUnpackedField) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] payload[8];\n"
      "  int n;\n"
      "  initial begin\n"
      "    n = 2;\n"
      "    {>> {payload with [0 +: n], n}} = 48'hAABB00000005;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("payload[0]")->value.ToUint64(), 0xAAu);
  EXPECT_EQ(f.ctx.FindVariable("payload[1]")->value.ToUint64(), 0xBBu);
  EXPECT_EQ(f.ctx.FindVariable("n")->value.ToUint64(), 5u);
}

TEST(StreamingDynamicDataSim, PackQueueWithRangeSelectsSubset) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  byte q[$];\n"
      "  logic [15:0] result;\n"
      "  initial begin\n"
      "    q.push_back(8'hAA);\n"
      "    q.push_back(8'hBB);\n"
      "    q.push_back(8'hCC);\n"
      "    result = {>> byte {q with [0 +: 2]}};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAABBu);
}

TEST(StreamingDynamicDataSim, PackQueueWithRangeBeyondSizeUsesDefault) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  byte q[$];\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    q.push_back(8'hAA);\n"
      "    q.push_back(8'hBB);\n"
      "    result = {>> byte {q with [0 +: 4]}};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAABB0000u);
}

TEST(StreamingDynamicDataSim, UnpackQueuePartialRangeKeepsRemainder) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  byte q[$];\n"
      "  initial begin\n"
      "    q.push_back(8'h11);\n"
      "    q.push_back(8'h22);\n"
      "    q.push_back(8'h33);\n"
      "    q.push_back(8'h44);\n"
      "    {>> byte {q with [1 +: 2]}} = 16'hEEFF;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* q = f.ctx.FindQueue("q");
  ASSERT_NE(q, nullptr);
  ASSERT_EQ(q->elements.size(), 4u);
  EXPECT_EQ(q->elements[0].ToUint64(), 0x11u);
  EXPECT_EQ(q->elements[1].ToUint64(), 0xEEu);
  EXPECT_EQ(q->elements[2].ToUint64(), 0xFFu);
  EXPECT_EQ(q->elements[3].ToUint64(), 0x44u);
}

TEST(StreamingDynamicDataSim, PackFourStateOversizeRangePadsWithX) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] arr[2];\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    arr[0] = 8'hAA;\n"
      "    arr[1] = 8'hBB;\n"
      "    result = {>> byte {arr with [0 +: 4]}};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].aval, 0xAABBFFFFu);
  EXPECT_EQ(var->value.words[0].bval, 0x0000FFFFu);
}

TEST(StreamingDynamicDataSim, PackTwoStateOversizeRangePadsWithZero) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [7:0] arr[2];\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    arr[0] = 8'hAA;\n"
      "    arr[1] = 8'hBB;\n"
      "    result = {>> byte {arr with [0 +: 4]}};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].aval, 0xAABB0000u);
  EXPECT_EQ(var->value.words[0].bval, 0u);
}

TEST(StreamingDynamicDataSim, PackDynamicArrayWithRangeSelectsSubset) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] d [] = '{8'hAA, 8'hBB, 8'hCC};\n"
      "  logic [15:0] result;\n"
      "  initial result = {>> byte {d with [0 +: 2]}};\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAABBu);
}

TEST(StreamingDynamicDataSim, OutOfRangeWithRangeNames11_4_14_4) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] cells[4];\n"
      "  initial {>> byte {cells with [0 +: 6]}} = 48'h112233445566;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "with-range exceeds fixed array bounds", 3,
                            "11.4.14.4"));
}

TEST(StreamingDynamicDataSim, OutOfRangeForwardWithRangeNames11_4_14_4) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int want;\n"
      "  logic [7:0] cells[4];\n"
      "  initial {>> {want, cells with [0 +: want]}} = {32'd9, 32'hAABBCCDD};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "with-range exceeds fixed array bounds", 4,
                            "11.4.14.4"));
}

TEST(StreamingDynamicDataSim,
     OutOfBoundsSelectElementIsChargedToTheGreedyQueueBudget) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  byte q[$];\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    q.push_back(8'hE7);\n"
      "    q.push_back(8'hE8);\n"
      "    q.push_back(8'hE9);\n"
      "    {>> {a[9], q}} = 24'hC3A55A;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* q = f.ctx.FindQueue("q");
  ASSERT_NE(q, nullptr);
  ASSERT_EQ(q->elements.size(), 2u);
  EXPECT_EQ(q->elements[0].ToUint64(), 0x87u);
  EXPECT_EQ(q->elements[1].ToUint64(), 0x4Au);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0x1Au);
}

TEST(StreamingDynamicDataSim,
     ForwardResolveOutOfBoundsSelectElementStillClaimsItsBit) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  logic [7:0] n;\n"
      "  logic [7:0] payload[4];\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    n = 8'hE0;\n"
      "    payload[0] = 8'h71;\n"
      "    payload[1] = 8'h72;\n"
      "    payload[2] = 8'h73;\n"
      "    payload[3] = 8'h74;\n"
      "    {>> {n, a[9], payload with [0 +: n]}} = 25'h05C35A;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.FindVariable("n")->value.ToUint64(), 0x02u);
  EXPECT_EQ(f.ctx.FindVariable("payload[0]")->value.ToUint64(), 0xC3u);
  EXPECT_EQ(f.ctx.FindVariable("payload[1]")->value.ToUint64(), 0x5Au);
  EXPECT_EQ(f.ctx.FindVariable("payload[2]")->value.ToUint64(), 0x73u);
  EXPECT_EQ(f.ctx.FindVariable("payload[3]")->value.ToUint64(), 0x74u);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0x1Au);
}

TEST(StreamingDynamicDataSim, UnpackFromAQueueSourceFillsADynamicArray) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int i_header, i_len, i_crc;\n"
      "  byte i_data[];\n"
      "  int o_header, o_len, o_crc;\n"
      "  byte o_data[];\n"
      "  int n, last;\n"
      "  initial begin\n"
      "    byte pkt[$];\n"
      "    i_header = 12;\n"
      "    i_len = 5;\n"
      "    i_crc = 42;\n"
      "    i_data = new[5];\n"
      "    i_data[0] = 1; i_data[1] = 2; i_data[2] = 3;\n"
      "    i_data[3] = 4; i_data[4] = 5;\n"
      "    pkt = {<< 8 {i_header, i_len, i_crc, i_data}};\n"
      "    {<< 8 {o_header, o_len, o_crc, o_data}} = pkt;\n"
      "    n = o_data.size();\n"
      "    last = o_data[4];\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.FindVariable("o_header")->value.ToUint64(), 12u);
  EXPECT_EQ(f.ctx.FindVariable("o_len")->value.ToUint64(), 5u);
  EXPECT_EQ(f.ctx.FindVariable("o_crc")->value.ToUint64(), 42u);
  EXPECT_EQ(f.ctx.FindVariable("n")->value.ToUint64(), 5u);
  EXPECT_EQ(f.ctx.FindVariable("last")->value.ToUint64(), 5u);
}

TEST(StreamingWithSim, PacketExampleThroughClassProperties) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class Packet;\n"
      "    int header; int len; byte payload[]; int crc;\n"
      "  endclass\n"
      "  byte stream[$];\n"
      "  initial begin\n"
      "    Packet p, q;\n"
      "    p = new; p.header = 32'h11223344; p.len = 3; p.crc = 6;\n"
      "    p.payload = new[3];\n"
      "    p.payload[0] = 1; p.payload[1] = 2; p.payload[2] = 3;\n"
      "    stream = {<< byte{p.header, p.len, p.payload, p.crc}};\n"
      "    q = new;\n"
      "    {<< byte{q.header, q.len, q.payload with [0 +: q.len], q.crc}} =\n"
      "        stream;\n"
      "    $display(\"%0d %h %0d %0d %0d %0d %0d %0d\", stream.size(),\n"
      "             q.header, q.len, q.payload[0], q.payload[1],\n"
      "             q.payload[2], q.crc, q.payload.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "15 11223344 3 1 2 3 6 3\n");
}

TEST(StreamingWithSim, ReverseUnpackRangeReadsAnEarlierTarget) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int header, len, crc; byte payload[];\n"
      "  byte stream[$];\n"
      "  initial begin\n"
      "    stream = {8'h06, 8'h00, 8'h00, 8'h00, 8'h03, 8'h02, 8'h01, 8'h03,\n"
      "              8'h00, 8'h00, 8'h00, 8'h44, 8'h33, 8'h22, 8'h11};\n"
      "    {<< byte{header, len, payload with [0 +: len], crc}} = stream;\n"
      "    $display(\"%h %0d %0d %0d %0d %0d %0d\", header, len, payload[0],\n"
      "             payload[1], payload[2], crc, payload.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "11223344 3 1 2 3 6 3\n");
}

TEST(StreamWithRangeSim, MissingItemsAreXAndDescendingRangesRunLeftToRight) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] q[$];\n"
                       "  logic [7:0] a [3:0], d [3:0];\n"
                       "  logic [31:0] r;\n"
                       "  logic [15:0] s;\n"
                       "  initial begin\n"
                       "    q = '{8'hAA, 8'hBB};\n"
                       "    r = {>> {q with [0 +: 4]}};\n"
                       "    a[3] = 8'h33; a[2] = 8'h22;\n"
                       "    s = {>> {a with [3:2]}};\n"
                       "    {>> {d with [3:2]}} = 16'h4455;\n"
                       "    $display(\"%h %h %h %h\", r, s, d[3], d[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "aabbxxxx 3322 44 55\n");
}

TEST(StreamingWithSim, ARangeOnAPropertysArrayStreamsTheItemsItNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  class P;\n"
                "    byte d[]; bit [7:0] q[$]; logic [7:0] f[4];\n"
                "    function bit [15:0] mid(); return {>>{d with [1 +: 2]}};\n"
                "    endfunction\n"
                "  endclass\n"
                "  typedef struct { byte f[4]; } S;\n"
                "  P p = new;\n"
                "  S s;\n"
                "  logic [15:0] a, b, c, d, e, g, h;\n"
                "  initial begin\n"
                "    p.d = '{8'h11, 8'h22, 8'h33, 8'h44};\n"
                "    p.q = '{8'h55, 8'h66, 8'h77};\n"
                "    p.f = '{8'h88, 8'h99, 8'haa, 8'hbb};\n"
                "    s.f = '{8'h01, 8'h02, 8'h03, 8'h04};\n"
                "    a = {>>{p.d with [1 +: 2]}}; b = {>>{p.q with [0:1]}};\n"
                "    c = {>>{p.f with [3 -: 2]}}; d = p.mid();\n"
                "    e = {>>{p.q with [2 +: 2]}}; g = {>>{p.f with [3:4]}};\n"
                "    h = {>>{s.f with [1:2]}};\n"
                "    $display(\"%h %h %h %h\", a, b, c, d);\n"
                "    $display(\"%h %h %h\", e, g, h);\n"
                "  end\n"
                "endmodule\n",
                f),
            "2233 5566 aabb 2233\n7700 bbxx 0203\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingWithSim, ARangeOnAFixedArrayMemberFillsTheItemsItNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class Q; byte v; endclass\n"
                 "  class P; byte f[4]; endclass\n"
                 "  typedef struct { byte f[4]; } S;\n"
                 "  P p = new;\n"
                 "  S s;\n"
                 "  Q h[2];\n"
                 "  byte c;\n"
                 "  initial begin\n"
                 "    h[0] = new; h[1] = new;\n"
                 "    {>>{p.f with [2:3]}} = 16'h5566;\n"
                 "    {>>{s.f with [1:2]}} = 16'h99aa;\n"
                 "    $display(\"%h%h%h%h %h%h%h%h\", p.f[0], p.f[1], p.f[2],\n"
                 "             p.f[3], s.f[0], s.f[1], s.f[2], s.f[3]);\n"
                 "    {>>{p.f with [3 +: 2], c}} = 16'h7788;\n"
                 "    $display(\"%h %h\", p.f[3], c);\n"
                 "    {>>{s.f with [3:4], c}} = 16'hbbcc;\n"
                 "    $display(\"%h %h\", s.f[3], c);\n"
                 "    {>>{h with [1:2], c}} = 16'hddee;\n"
                 "    $display(\"%h %h %h\", h[0].v, h[1].v, c);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "00005566 0099aa00\n77 88\nbb cc\n00 dd ee\n");
  for (const int kLine : {15, 17, 19}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "streaming unpack with-range exceeds fixed array bounds",
                      kLine, "11.4.14.4"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(StreamingWithSim, ARangeReadsAPropertyUnpackedBeforeIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { byte len; byte c; } Hdr;\n"
                 "  class H;\n"
                 "    byte n, p[];\n"
                 "    function int size(); return n; endfunction\n"
                 "    function void take(bit [23:0] w);\n"
                 "      {>>{n, p with [0 +: n]}} = w;\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  class G; Hdr hdr; endclass\n"
                 "  H h = new, k = h;\n"
                 "  G g = new;\n"
                 "  byte d[], q[$], a[4];\n"
                 "  initial begin\n"
                 "    {>>{h.n, d with [0 +: h.n]}} = 24'h023344;\n"
                 "    $display(\"%0d %h %h\", d.size(), d[0], d[1]);\n"
                 "    {>>{h.n, q with [0 +: h.n]}} = 16'h0155;\n"
                 "    $display(\"%0d %h\", q.size(), q[0]);\n"
                 "    {>>{h.n, a with [0 +: h.n]}} = 24'h026677;\n"
                 "    $display(\"%h %h %h\", a[0], a[1], a[2]);\n"
                 "    {>>{g.hdr, d with [0 +: g.hdr.len]}} = 24'h010088;\n"
                 "    $display(\"%0d %h %h\", d.size(), d[0], d[1]);\n"
                 "    {>>{h.n, d with [0 +: h.size()]}} = 24'h0199aa;\n"
                 "    $display(\"%h %h\", d[0], d[1]);\n"
                 "    {>>{h.n, d with [1 +: k.n]}} = 24'h02bbcc;\n"
                 "    $display(\"%0d %h %h %h\", d.size(), d[0], d[1], d[2]);\n"
                 "    h.take(24'h01ddee);\n"
                 "    $display(\"%0d %h %h\", h.p.size(), h.p[0], h.p[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 33 44\n1 55\n66 77 00\n2 88 44\n99 44\n3 99 bb cc\n1 dd 00\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingWithSim, ARangeReadsAnEarlierTargetBesideAnyOtherTarget) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class H; byte n; endclass\n"
          "  class C; byte n; byte f[2]; endclass\n"
          "  H hs[3], o = new;\n"
          "  C c = new;\n"
          "  byte n, z, d[], q[$], a[2], m[1:0][2];\n"
          "  initial begin\n"
          "    foreach (hs[i]) hs[i] = new;\n"
          "    {>>{n, hs with [0 +: n]}} = 24'h021122;\n"
          "    $display(\"%h %h %h\", hs[0].n, hs[1].n, hs[2].n);\n"
          "    {>>{n, d with [0 +: n], q, z}} = 48'h021122334455;\n"
          "    $display(\"%0d %h %0d %h %h\", d.size(), d[1], q.size(), q[0], "
          "z);\n"
          "    {>>{o, d with [0 +: o.n]}} = 24'h026677;\n"
          "    $display(\"%h %h\", d[0], d[1]);\n"
          "    {>>{n, a, m, d with [0 +: $signed(n)]}} = "
          "72'h011122334455667788;\n"
          "    $display(\"%h %h %h %h %h %h\", a[0], a[1], m[1][0], m[1][1],\n"
          "             m[0][0], m[0][1]);\n"
          "    $display(\"%h %h\", d[0], d[1]);\n"
          "    {>>{c, d with [0 +: {1'b0, c.n}]}} = 40'h02aabbccdd;\n"
          "    $display(\"%h %h %h %h\", c.f[0], c.f[1], d[0], d[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "11 22 00\n2 22 2 33 55\n66 77\n11 22 33 44 55 66\n77 77\naa bb cc dd\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingWithSim, ARangeNamesNothingOutsideItsArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [7:0] a[2:5], b[-2:1], c;\n"
                 "  byte q[$];\n"
                 "  integer u;\n"
                 "  logic [23:0] r, s;\n"
                 "  logic [15:0] v, w, x, y;\n"
                 "  initial begin\n"
                 "    a = '{8'h22, 8'h33, 8'h44, 8'h55};\n"
                 "    b = '{8'h66, 8'h77, 8'h88, 8'h99};\n"
                 "    q = '{8'h01, 8'h02, 8'h03, 8'h04}; c = 8'hee;\n"
                 "    r = {>>{a with [0 +: 3]}}; s = {>>{a with [3 -: 3]}};\n"
                 "    v = {>>{a with [1:2]}}; w = {>>{a with [1], c}};\n"
                 "    x = {>>{b with [-1 +: 2]}}; y = {>>{a with [u], c}};\n"
                 "    $display(\"%h %h %h %h %h %h\", r, s, v, w, x, y);\n"
                 "    v = {>>{q with [3:1], c}}; w = {>>{q with [0:u], c}};\n"
                 "    $display(\"%h %h\", v, w);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "xxxx22 xx2233 xx22 xxee 7788 xxee\nee00 ee00\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingWithSim, AnUnpackRangeBelowItsArrayIsReportedAndTakesNoBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [7:0] a[2:5], b[-2:1], c;\n"
                 "  byte q[$];\n"
                 "  initial begin\n"
                 "    a = '{4{8'h00}}; b = '{4{8'h00}}; q = '{8'h01, 8'h02};\n"
                 "    {>>{b with [-2:-1]}} = 16'h1122;\n"
                 "    $display(\"%h %h %h\", b[-2], b[-1], b[0]);\n"
                 "    {>>{q with [1:0], c}} = 8'h33;\n"
                 "    $display(\"%0d %h %h\", q.size(), q[1], c);\n"
                 "    {>>{a with [0 +: 3], c}} = 16'h4455;\n"
                 "    $display(\"%h %h %h\", a[2], a[3], c);\n"
                 "    {>>{a with [1:3], c}} = 24'h667788;\n"
                 "    $display(\"%h %h %h\", a[2], a[3], c);\n"
                 "    {>>{a with [3 -: 4], c}} = 24'h99aabb;\n"
                 "    $display(\"%h %h %h\", a[2], a[3], c);\n"
                 "    {>>{a with [1], c}} = 8'hcc;\n"
                 "    $display(\"%h %h\", a[2], c);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11 22 00\n2 02 33\n44 00 55\n66 77 88\n99 aa bb\n99 cc\n");
  for (const int kLine : {10, 12, 14, 16}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "streaming unpack with-range exceeds fixed array bounds",
                      kLine, "11.4.14.4"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(StreamingWithSim, ANegativeRangeOnAQueueIsReportedInARun) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  byte q[$];\n"
                       "  int lo = -1;\n"
                       "  initial begin\n"
                       "    {>>{q with [lo:0]}} = 16'h3344;\n"
                       "    $display(\"done\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "done\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a with range on a dynamic array or queue shall be non-negative", 5,
      "11.4.14.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(StreamingDynamicDataSim, AQueueLeavesAFixedArrayItsBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C; byte q[$]; byte a[2]; endclass\n"
          "  byte q[$], d[], a[3], m[2][2];\n"
          "  C o = new;\n"
          "  initial begin\n"
          "    {>>{q, a}} = 40'h1122334455;\n"
          "    $display(\"%0d %h %h %h %h\", q.size(), q[1], a[0], a[1],\n"
          "             a[2]);\n"
          "    {>>{d, m}} = 40'h1122334455;\n"
          "    $display(\"%0d %h %h %h\", d.size(), d[0], m[0][0], "
          "m[1][1]);\n"
          "    {>>{a, q}} = 40'h66778899aa;\n"
          "    $display(\"%h %h %0d %h\", a[0], a[2], q.size(), q[1]);\n"
          "    {>>{o.q, o.a}} = 32'h01020304;\n"
          "    $display(\"%0d %h %h %h\", o.q.size(), o.q[1], o.a[0],\n"
          "             o.a[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 22 33 44 55\n1 11 22 55\n66 88 2 aa\n2 02 03 04\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingDynamicDataSim, AStringTargetTakesWhatTheFixedItemsLeave) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; string s; byte z; endclass\n"
                       "  typedef struct { byte n; string t; byte c; } S;\n"
                       "  byte n, c, q[$];\n"
                       "  string s, as[2];\n"
                       "  C o = new;\n"
                       "  S v;\n"
                       "  initial begin\n"
                       "    {>>{n, s, c}} = 32'h01686902;\n"
                       "    $display(\"%h %s %h\", n, s, c);\n"
                       "    {>>{s}} = 24'h616263;\n"
                       "    $display(\"%s\", s);\n"
                       "    {>>{q, s}} = 16'h1122;\n"
                       "    $display(\"%0d %0d\", q.size(), s.len());\n"
                       "    {>>{o.s, c}} = 24'h78797a;\n"
                       "    $display(\"%s %h\", o.s, c);\n"
                       "    {>>{o}} = 32'h68657903;\n"
                       "    $display(\"%s %h\", o.s, o.z);\n"
                       "    {>>{v}} = 32'h046f6b05;\n"
                       "    $display(\"%h %s %h\", v.n, v.t, v.c);\n"
                       "    as[1] = \"old\";\n"
                       "    {>>{as, c}} = 24'h717206;\n"
                       "    $display(\"%s %0d %h\", as[0], as[1].len(), c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "01 hi 02\nabc\n2 0\nxy 7a\nhey 03\n04 ok 05\nqr 0 06\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingDynamicDataSim, AnUnwrittenStringOfAClassTakesWhatIsLeft) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    string a[2], s;\n"
                       "    static string u;\n"
                       "    byte z;\n"
                       "    function void whole(bit [23:0] w);\n"
                       "      {>>{s, z}} = w;\n"
                       "    endfunction\n"
                       "    function void element(bit [23:0] w);\n"
                       "      {>>{a[0], z}} = w;\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C o = new;\n"
                       "  byte c;\n"
                       "  initial begin\n"
                       "    {>>{o.a[1], c}} = 24'h616263;\n"
                       "    $display(\"%s %h\", o.a[1], c);\n"
                       "    o.whole(24'h646566);\n"
                       "    $display(\"%s %h\", o.s, o.z);\n"
                       "    o.element(24'h676869);\n"
                       "    $display(\"%s %h\", o.a[0], o.z);\n"
                       "    {>>{C::u, c}} = 24'h6a6b6c;\n"
                       "    $display(\"%s %h\", C::u, c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "ab 63\nde 66\ngh 69\njk 6c\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
