#include <gtest/gtest.h>

#include <algorithm>
#include <sstream>
#include <string>
#include <vector>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string RunInLoopBlock(const std::string& items,
                           const std::string& report) {
  SimFixture f;
  return RunCapture(
      "module t;\n"
      "  logic clk = 0;\n"
      "  int got [0:3];\n"
      "  int hits [0:3];\n"
      "  function automatic void put(int k, int v);\n"
      "    got[k] = v;\n"
      "  endfunction\n"
      "  initial repeat (4) #5 clk = ~clk;\n"
      "  for (genvar i = 2; i <= 3; i++) begin : g\n"
      "    localparam int K = i;\n" +
          items +
          "  end\n"
          "  initial #30 $display(" +
          report +
          ");\n"
          "endmodule\n",
      f);
}

constexpr const char* kGot = "\"%0d %0d\", got[2], got[3]";

TEST(LoopGenerateAssertionActionSim, DISABLED_ACoverPropertyPassReadsTheIndex) {
  EXPECT_EQ(RunInLoopBlock(
                "    cover property (@(posedge clk) 1) got[K] = i;\n", kGot),
            "2 3\n");
}

TEST(LoopGenerateAssertionActionSim,
     DISABLED_AnAssertPropertyPassReadsTheIndex) {
  EXPECT_EQ(RunInLoopBlock(
                "    assert property (@(posedge clk) 1) got[K] = i;\n", kGot),
            "2 3\n");
}

TEST(LoopGenerateAssertionActionSim, DISABLED_AnElseActionReadsTheIndex) {
  for (const std::string& kind : {"assert", "assume"}) {
    EXPECT_EQ(RunInLoopBlock("    " + kind +
                                 " property (@(posedge clk) 0) else got[K] = "
                                 "i;\n",
                             kGot),
              "2 3\n")
        << kind;
  }
}

TEST(LoopGenerateAssertionActionSim,
     DISABLED_ACoverSequenceActionReadsTheIndex) {
  EXPECT_EQ(RunInLoopBlock(
                "    cover sequence (@(posedge clk) 1) got[K] = i;\n", kGot),
            "2 3\n");
}

TEST(LoopGenerateAssertionActionSim,
     DISABLED_ANestedLoopsActionReadsBothIndices) {
  EXPECT_EQ(RunInLoopBlock("    for (genvar j = 5; j <= 5; j++) begin : h\n"
                           "      cover property (@(posedge clk) 1)\n"
                           "        got[K] = i * 10 + j;\n"
                           "    end\n",
                           kGot),
            "25 35\n");
}

TEST(LoopGenerateAssertionActionSim,
     DISABLED_AnExpressionAndASelectReadTheIndex) {
  EXPECT_EQ(RunInLoopBlock("    cover property (@(posedge clk) 1) begin\n"
                           "      got[K] = i * 10;\n"
                           "      hits[i] = 1;\n"
                           "    end\n",
                           "\"%0d %0d %0d %0d %0d %0d\", got[2], got[3], "
                           "hits[0], hits[1], hits[2], hits[3]"),
            "20 30 0 0 1 1\n");
}

std::vector<std::string> SortedLines(const std::string& text) {
  std::vector<std::string> lines;
  std::istringstream in(text);
  for (std::string line; std::getline(in, line);) lines.push_back(line);
  std::sort(lines.begin(), lines.end());
  return lines;
}

struct LoopUnit {
  const char* head;
  const char* tail;
};

constexpr LoopUnit kLoopUnits[] = {
    {"module top;\n", "endmodule\n"},
    {"interface host;\n",
     "endinterface\nmodule top;\n  host h();\nendmodule\n"},
    {"program host;\n", "endprogram\nmodule top;\n  host h();\nendmodule\n"},
};

void ExpectEachLoopInstancePrints(const std::string& items,
                                  const std::vector<std::string>& lines) {
  for (const LoopUnit& unit : kLoopUnits) {
    const std::string kSrc = std::string(unit.head) +
                             "  for (genvar k = 1; k <= 2; k++) begin : g\n" +
                             items + "  end\n" + unit.tail;
    SimFixture f;
    EXPECT_EQ(SortedLines(RunCapture(kSrc, f)), lines) << kSrc;
    EXPECT_FALSE(f.has_errors) << kSrc;
  }
}

TEST(LoopGenerateArraySim, EachInstancesQueuesHoldTheirOwnElements) {
  ExpectEachLoopInstancePrints(
      "    int q [$];\n"
      "    int qi [$] = '{k, k + 10};\n"
      "    int qb [$:2] = '{k * 5};\n"
      "    initial begin\n"
      "      q.push_back(k * 3);\n"
      "      q.push_back(7);\n"
      "      qi.push_front(9);\n"
      "      qb.push_back(6);\n"
      "      $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", k, q.size(),\n"
      "               q[0], q[1], qi.size(), qi[0], qi[2], qb.size(), qb[0]);\n"
      "    end\n",
      {"1 2 3 7 3 9 11 2 5", "2 2 6 7 3 9 12 2 10"});
}

TEST(LoopGenerateArraySim, EachInstancesDynamicArraysHoldTheirOwnElements) {
  ExpectEachLoopInstancePrints(
      "    int d [];\n"
      "    int di [] = '{k, k + 1, k + 2};\n"
      "    initial begin\n"
      "      d = new[k + 1];\n"
      "      d[0] = k * 4;\n"
      "      $display(\"%0d %0d %0d %0d %0d\", k, d.size(), d[0], di.size(),\n"
      "               di[2]);\n"
      "    end\n",
      {"1 2 4 3 3", "2 3 8 3 4"});
}

TEST(LoopGenerateArraySim, EachInstancesAssociativeArraysHoldTheirOwnEntries) {
  ExpectEachLoopInstancePrints(
      "    int a [int];\n"
      "    int ai [int] = '{3: k * 7, default: -1};\n"
      "    int s [string];\n"
      "    initial begin\n"
      "      a[k + 4] = 9;\n"
      "      s[\"x\"] = k;\n"
      "      $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", k, a.num(),\n"
      "               a.exists(k + 4), a[k + 4], ai.num(), ai[3], ai[0],\n"
      "               s[\"x\"]);\n"
      "    end\n",
      {"1 1 1 9 1 7 -1 1", "2 1 1 9 1 14 -1 2"});
}

TEST(LoopGenerateArraySim, EachInstancesArraysOfArraysHoldTheirOwnElements) {
  ExpectEachLoopInstancePrints(
      "    int fq [2][$];\n"
      "    int af [int][2] = '{3: '{k, 8}};\n"
      "    int aq [string][$] = '{\"p\": '{k, k + 1}};\n"
      "    initial begin\n"
      "      fq[1].push_back(k + 20);\n"
      "      fq[1].push_back(k);\n"
      "      $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", k,\n"
      "               fq[1].size(), fq[1][0], fq[1][1], fq[0].size(),\n"
      "               af.num(), af[3][0], aq[\"p\"].size(), aq[\"p\"][1]);\n"
      "    end\n",
      {"1 2 21 1 0 1 1 2 2", "2 2 22 2 0 1 2 2 3"});
}

TEST(LoopGenerateAssertionActionSim, DISABLED_EachDesignElementReadsTheIndex) {
  const std::string kBody =
      "  for (genvar i = 2; i <= 3; i++) begin : g\n"
      "    cover property (@(posedge clk) 1) $display(\"%m %0d\", i);\n"
      "  end\n";
  SimFixture f;
  std::string out = RunCapture("interface ifc(input logic clk);\n" + kBody +
                                   "endinterface\n"
                                   "checker chk(logic clk);\n" +
                                   kBody +
                                   "endchecker\n"
                                   "program prg(input logic clk);\n" +
                                   kBody +
                                   "endprogram\n"
                                   "module t;\n"
                                   "  logic clk = 0;\n"
                                   "  initial repeat (2) #5 clk = ~clk;\n"
                                   "  ifc u(clk);\n"
                                   "  chk c(clk);\n"
                                   "  prg p(clk);\n"
                                   "endmodule\n",
                               f);
  EXPECT_EQ(SortedLines(out), (std::vector<std::string>{
                                  "t.c.g[2] 2", "t.c.g[3] 3", "t.p.g[2] 2",
                                  "t.p.g[3] 3", "t.u.g[2] 2", "t.u.g[3] 3"}));
}

TEST(LoopGenerateAssertionActionSim, AnImmediateAssertionsActionsReadTheIndex) {
  EXPECT_EQ(RunInLoopBlock("    initial begin\n"
                           "      assert (1) got[K] = i;\n"
                           "      assert (0) else hits[K] = i;\n"
                           "    end\n",
                           "\"%0d %0d %0d %0d\", got[2], got[3], hits[2], "
                           "hits[3]"),
            "2 3 2 3\n");
}

TEST(LoopGenerateAssertionActionSim, ADeferredAssertionsActionReadsTheIndex) {
  EXPECT_EQ(RunInLoopBlock(
                "    always @(posedge clk) assert #0 (1) put(K, i);\n", kGot),
            "2 3\n");
}

TEST(LoopGenerateAssertionActionSim,
     AProceduralConcurrentAssertionsActionReadsTheIndex) {
  EXPECT_EQ(
      RunInLoopBlock(
          "    always @(posedge clk) cover property (1) got[K] = i;\n", kGot),
      "2 3\n");
}

TEST(LoopGenerateAssertionActionSim, ALocalparamOfTheIndexIsReadInTheAction) {
  EXPECT_EQ(
      RunInLoopBlock("    cover property (@(posedge clk) 1) got[K] = K * 10;\n",
                     kGot),
      "20 30\n");
}

TEST(LoopGenerateHierarchicalNameSim, ANegativeIndexNamesItsInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  for (genvar i = -1; i < 1; i++) begin : g\n"
                       "    int x = i + 7;\n"
                       "  end\n"
                       "  initial #1 $display(\"%0d %0d\", g[-1].x, g[0].x);\n"
                       "endmodule\n",
                       f),
            "6 7\n");
}

TEST(LoopIndexLocalparamSim, AnArrayInitializerReadsItsOwnInstancesValues) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  for (genvar i = 0; i < 2; i++) begin : g\n"
          "    int s = i + 7;\n"
          "    logic [7:0] v = i + 9;\n"
          "    localparam int L = i + 4;\n"
          "    int sl = L;\n"
          "    int ga [2] = '{i + 1, i + 2};\n"
          "    int gl [2] = '{L, L};\n"
          "    int gm [2][2] = '{'{i, L}, '{L, i}};\n"
          "    int gq [$] = '{i, L};\n"
          "    int gd [] = '{L, i};\n"
          "    int gaa [int] = '{0: L, 1: i};\n"
          "    initial #(i + 2) $display(\"in %0d %0d %0d %0d %0d %0d %0d "
          "%0d\", ga[0], ga[1], gq[0], gq[1], gd[0], gd[1], gaa[0], "
          "gaa[1]);\n"
          "  end\n"
          "  initial #1 $display(\"s %0d %0d v %0d %0d sl %0d %0d ga %0d %0d "
          "%0d %0d gl %0d %0d gm %0d %0d\", g[0].s, g[1].s, g[0].v, g[1].v, "
          "g[0].sl, g[1].sl, g[0].ga[0], g[0].ga[1], g[1].ga[0], g[1].ga[1], "
          "g[1].gl[0], g[1].gl[1], g[1].gm[0][0], g[1].gm[1][0]);\n"
          "endmodule\n",
          f),
      "s 7 8 v 9 10 sl 4 5 ga 1 2 2 3 gl 5 5 gm 1 5\n"
      "in 1 2 0 4 4 0 4 0\n"
      "in 2 3 1 5 5 1 5 1\n");
}

TEST(GenerateBlockPrimitiveSim, AGateInALoopBlockDrivesItsOwnBits) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [3:0] a = 4'b1100, b = 4'b1010;\n"
                       "  wire [3:0] o;\n"
                       "  for (genvar i = 0; i < 4; i++) begin : g\n"
                       "    and a1(o[i], a[i], b[i]);\n"
                       "  end\n"
                       "  initial #1 $display(\"%b\", o);\n"
                       "endmodule\n",
                       f),
            "1000\n");
}

TEST(GenerateBlockPrimitiveSim, AMosSwitchInALoopBlockPassesItsOwnBits) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [1:0] d = 2'b10;\n"
                       "  logic c = 1;\n"
                       "  wire [1:0] y;\n"
                       "  for (genvar i = 0; i < 2; i++) begin : g\n"
                       "    nmos n1(y[i], d[i], c);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 $display(\"%b\", y);\n"
                       "    c = 0;\n"
                       "    #1 $display(\"%b\", y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "10\nzz\n");
}

TEST(GenerateBlockPrimitiveSim, AMosSwitchInAConditionalBlockConducts) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic d = 1, c = 1;\n"
                       "  wire y;\n"
                       "  if (1) begin : g\n"
                       "    nmos n1(y, d, c);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 $display(\"%b\", y);\n"
                       "    c = 0;\n"
                       "    #1 $display(\"%b\", y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\nz\n");
}

TEST(GenerateBlockPrimitiveSim,
     DISABLED_APassSwitchInALoopBlockJoinsItsOwnPair) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [1:0] da = 2'b01;\n"
                       "  logic [1:0] db = 2'bzz;\n"
                       "  logic c = 1;\n"
                       "  wire [1:0] a, b;\n"
                       "  assign a = da;\n"
                       "  assign b = db;\n"
                       "  for (genvar i = 0; i < 2; i++) begin : g\n"
                       "    tranif1 t1(a[i], b[i], c);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 $display(\"%b\", b);\n"
                       "    da = 2'bzz;\n"
                       "    db = 2'b10;\n"
                       "    #1 $display(\"%b\", a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "01\n10\n");
}

TEST(GenerateBlockPrimitiveSim, APassSwitchInAConditionalBlockJoinsBothWays) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic da = 1, db = 1'bz;\n"
                       "  wire a, b;\n"
                       "  assign a = da;\n"
                       "  assign b = db;\n"
                       "  if (1) begin : g\n"
                       "    tran t1(a, b);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 $display(\"%b\", b);\n"
                       "    da = 1'bz;\n"
                       "    db = 0;\n"
                       "    #1 $display(\"%b\", a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n0\n");
}

TEST(GenerateBlockPrimitiveSim, AUdpInAConditionalBlockDrivesFromItsTable) {
  SimFixture f;
  EXPECT_EQ(RunCapture("primitive udp_inv(output y, input a);\n"
                       "  table\n"
                       "    0 : 1;\n"
                       "    1 : 0;\n"
                       "  endtable\n"
                       "endprimitive\n"
                       "module t;\n"
                       "  logic a = 0;\n"
                       "  wire y;\n"
                       "  if (1) begin : g\n"
                       "    udp_inv u(y, a);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 $display(\"%b\", y);\n"
                       "    a = 1;\n"
                       "    #1 $display(\"%b\", y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n0\n");
}

TEST(BeginlessLoopBodySim, ADeclarationHidesTheModuleNameInEachInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int x = 100;\n"
                       "  for (genvar i = 0; i < 2; i++)\n"
                       "    int x = i;\n"
                       "  initial #1 $display(\"%0d\", x);\n"
                       "endmodule\n",
                       f),
            "100\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BeginlessLoopBodySim, ANestedConstructFormsAScopePerInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int out [0:3];\n"
                       "  for (genvar i = 0; i < 2; i++)\n"
                       "    for (genvar j = 0; j < 2; j++)\n"
                       "      initial out[i * 2 + j] = i * 10 + j;\n"
                       "  initial #1 $display(\"%0d %0d %0d %0d\", out[0], "
                       "out[1], out[2], out[3]);\n"
                       "endmodule\n",
                       f),
            "0 1 10 11\n");
}

TEST(BeginlessLoopBodySim, AProceduresStaticLocalIsEachInstances) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int out [0:1];\n"
                       "  for (genvar i = 0; i < 2; i++)\n"
                       "    initial begin : p\n"
                       "      static int n = 0;\n"
                       "      #(i + 1) n = n + 1;\n"
                       "      out[i] = n;\n"
                       "    end\n"
                       "  initial #5 $display(\"%0d %0d\", out[0], out[1]);\n"
                       "endmodule\n",
                       f),
            "1 1\n");
}

TEST(LoopIndexLocalparamSim, ItExistsInAProgramsLoopBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("program t;\n"
                       "  int out [0:2];\n"
                       "  for (genvar i = 0; i < 3; i++) begin : g\n"
                       "    initial out[i] = i + 40;\n"
                       "  end\n"
                       "  initial #1 $display(\"%0d %0d %0d\", out[0], "
                       "out[1], out[2]);\n"
                       "endprogram\n"
                       "module tb; t u(); endmodule\n",
                       f),
            "40 41 42\n");
}

TEST(LoopIndexLocalparamSim, DISABLED_ItIsAThirtyTwoBitInteger) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  for (genvar i = 0; i < 2; i++) begin : g\n"
                       "    localparam int B = $bits(i);\n"
                       "    initial #(i + 1) $display(\"%0d %0d\", B, "
                       "$bits(i));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "32 32\n32 32\n");
}

TEST(UnnamedGenerateBlockSim, ANameIsReadByItsSimpleNameWithinTheBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  if (1) begin\n"
                       "    int a = 7;\n"
                       "    initial #1 $display(\"%0d\", a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7\n");
}

TEST(UnnamedGenerateBlockSim, DISABLED_ANameReachesANamedBlockNestedInIt) {
  for (const std::string& header :
       {"  if (1) begin\n", "  for (genvar i = 0; i < 1; i++) begin\n"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture("module t;\n" + header +
                             "    if (1) begin : n\n"
                             "      int x = 5;\n"
                             "    end\n"
                             "    initial #1 $display(\"%0d\", n.x);\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "5\n")
        << header;
  }
}

TEST(LoopGenerateArraySim, ABlocksVariableSizeArraysAreNamedFromOutside) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  for (genvar k = 0; k < 1; k++) begin : gb\n"
      "    int dy[] = '{3, 4};\n"
      "    int qu[$] = '{5, 6};\n"
      "    int aa[int] = '{1: 7};\n"
      "    int e [][2:3][0:1];\n"
      "    int fa [2] = '{4, 5};\n"
      "    if (1) begin : gn\n"
      "      int qn[$] = '{k + 2};\n"
      "    end\n"
      "    initial begin e = new[1]; e[0][3][1] = 5; qu.push_back(9); end\n"
      "    initial #3 $display(\"in %0d %0d %0d %p\", qu.size(), dy.size(), "
      "aa.num(), qu);\n"
      "  end\n"
      "  if (1) begin : gi\n"
      "    int qu[$] = '{1, 9};\n"
      "    initial #4 $display(\"gi %0d %p\", qu.size(), qu);\n"
      "  end\n"
      "  case (2)\n"
      "    2: begin : gc\n"
      "      int qu[$] = '{8};\n"
      "      int dy[] = '{6, 7};\n"
      "    end\n"
      "  endcase\n"
      "  function automatic int qs(int v [$]);\n"
      "    return v.size() * 10 + v[0];\n"
      "  endfunction\n"
      "  function automatic int qd(int v []);\n"
      "    return v.size() * 10 + v[1];\n"
      "  endfunction\n"
      "  function automatic int qa(int v [int]);\n"
      "    return v.num() * 10 + v[1];\n"
      "  endfunction\n"
      "  int x [$];\n"
      "  initial begin\n"
      "    #1;\n"
      "    x = gb[0].qu;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", "
      "gb[0].dy.size(), gb[0].dy[1], gb[0].qu.size(), gb[0].qu[2], "
      "gb[0].aa.num(), gb[0].aa[1], gb[0].e[0][3][1], gb[0].fa[1], "
      "gi.qu.size(), gi.qu[1]);\n"
      "    $display(\"%p %p %p %p %0d %0d %0d %0d %p\", gb[0].qu, gb[0].dy, "
      "gb[0].aa, gb[0].gn.qn, qs(gb[0].qu), qd(gb[0].dy), qa(gb[0].aa), "
      "qs(gi.qu), x);\n"
      "    $display(\"%0d %0d %p %p\", gc.qu.size(), gc.dy[1], gc.qu, "
      "gi.qu);\n"
      "    gb[0].qu.push_back(8);\n"
      "    gb[0].dy = new[5];\n"
      "    gb[0].aa[4] = 2;\n"
      "  end\n"
      "  for (genvar k = 0; k < 1; k++) begin : chk\n"
      "    initial #2 $display(\"%0d %0d %0d\", gb[0].qu.size(), "
      "gb[0].dy.size(), gb[0].aa.num());\n"
      "  end\n"
      "  initial #5 $display(\"%0d %0d %0d\", gb[0].qu[3], gb[0].dy.size(), "
      "gb[0].aa[4]);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "2 4 3 9 1 7 5 5 2 9\n"
            "'{5, 6, 9} '{3, 4} '{1:7} '{2} 35 24 17 21 '{5, 6, 9}\n"
            "1 7 '{8} '{1, 9}\n"
            "4 5 2\n"
            "in 4 5 2 '{5, 6, 9, 8}\n"
            "gi 2 '{1, 9}\n"
            "8 5 2\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(LoopIndexSim, ANestedBlocksOwnDeclarationHidesIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  for (genvar i = 1; i < 2; i++) begin : l\n"
                       "    if (1) begin : b\n"
                       "      localparam int i = 7;\n"
                       "      logic [i:0] v;\n"
                       "      wire [3:0] w = i;\n"
                       "      function automatic int f();\n"
                       "        return i;\n"
                       "      endfunction\n"
                       "      initial #1 $write(\"%0d %0d %0d %0d \",\n"
                       "                        i, $bits(v), w, f());\n"
                       "      if (1) begin : c\n"
                       "        initial #2 $write(\"%0d \", i);\n"
                       "      end\n"
                       "    end\n"
                       "    if (1) begin : d\n"
                       "      int i = 5;\n"
                       "      initial #3 $write(\"%0d \", i);\n"
                       "    end\n"
                       "    initial #4 $display(\"%0d\", i);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7 8 7 7 7 5 1\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

constexpr const char* kCoversTheIndex =
    "covergroup cg;\n"
    "  coverpoint v { bins a = {i}; bins b = {3}; }\n"
    "endgroup\n";

std::string CoverageOfOneThenTwo(const std::string& in_loop,
                                 const std::string& in_nested) {
  SimFixture f;
  std::string out = RunCapture(
      "module top;\n"
      "  bit [1:0] v;\n"
      "  for (genvar i = 1; i < 2; i++) begin : l\n" +
          in_loop +
          "    if (1) begin : g\n"
          "      localparam int i = 2;\n" +
          in_nested +
          "      cg c = new;\n"
          "      initial begin\n"
          "        #1 v = 1; c.sample();\n"
          "        $write(\"%0.2f \", c.get_inst_coverage());\n"
          "        v = 2; c.sample();\n"
          "        $display(\"%0.2f\", c.get_inst_coverage());\n"
          "      end\n"
          "    end\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  return out;
}

TEST(LoopIndexSim, ACovergroupReadsTheNameWhereItIsDeclared) {
  EXPECT_EQ(CoverageOfOneThenTwo("", kCoversTheIndex), "0.00 50.00\n");
  EXPECT_EQ(CoverageOfOneThenTwo(kCoversTheIndex, ""), "50.00 50.00\n");
}

TEST(LoopIndexSim, AGenvarHidesARealParameterInTheLoopsCondition) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  localparam real k = 1.5;\n"
                       "  if (1) begin : b\n"
                       "    genvar k;\n"
                       "    for (k = 1; $rtoi(k * 2.0) < 4; k++) begin : g\n"
                       "      initial $display(\"%0d\", k);\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(LoopIndexSim, TheIndexHidesARealParameterInTheBlock) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  localparam real k = 1.5;\n"
                 "  if (1) begin : b\n"
                 "    genvar k;\n"
                 "    for (k = 2; k < 4; k++) begin : g\n"
                 "      localparam real H = k / 4.0;\n"
                 "    end\n"
                 "  end\n"
                 "  initial $display(\"%0.3f %0.3f\", b.g[2].H, b.g[3].H);\n"
                 "endmodule\n",
                 f),
      "0.500 0.750\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

}  // namespace
