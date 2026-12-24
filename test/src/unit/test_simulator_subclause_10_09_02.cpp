#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/eval_array.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

std::string WideStructSource(std::string_view body) {
  return std::string(
             "module t;\n"
             "  typedef struct packed {\n"
             "    logic [7:0] a;\n"
             "    logic [63:0] b;\n"
             "  } wide_t;\n"
             "  wide_t w1, w2;\n"
             "  initial begin\n") +
         std::string(body) +
         "  end\n"
         "endmodule\n";
}

TEST(StructPatternSimulation,
     WideStructNamedPatternPlacesAMemberAboveTheFirstWord) {
  SimFixture f;
  auto* var = RunAndFindVar(
      WideStructSource("    w1 = '{a: 8'hA5, b: 64'h42};\n"), f, "w1");
  ASSERT_NE(var, nullptr);
  ASSERT_EQ(var->value.nwords, 2u);
  EXPECT_EQ(var->value.words[1].aval, 0xA5u);
  EXPECT_EQ(var->value.words[0].aval, 0x42u);
  EXPECT_EQ(var->value.words[1].bval, 0u);
  EXPECT_EQ(var->value.words[0].bval, 0u);
}

TEST(StructPatternSimulation, NamedStructPatternCarriesAnUnknownMemberValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = '{a: 8'bxxxxxxxx, b: 8'h42};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "xxxxxxxx01000010");
}

TEST(StructPatternSimulation,
     WideStructNamedPatternAgreesWithThePositionalSpelling) {
  SimFixture f;
  auto* design =
      ElaborateSrc(WideStructSource("    w1 = '{a: 8'bxxxxxxxx, b: 64'h42};\n"
                                    "    w2 = '{8'bxxxxxxxx, 64'h42};\n"),
                   f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* keyed = f.ctx.FindVariable("w1");
  auto* positional = f.ctx.FindVariable("w2");
  ASSERT_NE(keyed, nullptr);
  ASSERT_NE(positional, nullptr);
  ASSERT_EQ(keyed->value.nwords, positional->value.nwords);
  for (uint32_t i = 0; i < keyed->value.nwords; ++i) {
    SCOPED_TRACE(testing::Message() << "word " << i);
    EXPECT_EQ(keyed->value.words[i].aval, positional->value.words[i].aval);
    EXPECT_EQ(keyed->value.words[i].bval, positional->value.words[i].bval);
  }
}

TEST(StructPatternSimulation,
     WideStructDefaultKeyPlacesEveryMemberAboveTheFirstWord) {
  SimFixture f;
  auto* var =
      RunAndFindVar(WideStructSource("    w1 = '{default: 8'hA5};\n"), f, "w1");
  ASSERT_NE(var, nullptr);
  ASSERT_EQ(var->value.nwords, 2u);
  EXPECT_EQ(var->value.words[1].aval, 0xA5u);
  EXPECT_EQ(var->value.words[0].aval, 0xA5u);
}

TEST(StructPatternSimulation, NamedStructPatternWithDefault) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = pair_t'{a: 8'd10, default: 8'd99};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 2659u);
}

TEST(StructPatternSimulation, NamedStructPatternOnlyDefault) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = pair_t'{default: 8'd55};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 14135u);
}

TEST(StructPatternSimulation, NestedAssignmentPatternEvaluates) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  typedef struct { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  typedef struct { pair_t p1; pair_t p2; } nested_t;\n"
      "  nested_t n;\n"
      "  initial begin\n"
      "    n = '{'{8'd1, 8'd2}, '{8'd3, 8'd4}};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_FALSE(f.has_errors);
}

TEST(StructPatternSimulation, PositionalWithExpression) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { int x; int y; } pair_t;\n"
      "  pair_t s;\n"
      "  int k;\n"
      "  initial begin\n"
      "    k = 1;\n"
      "    s = pair_t'{1, 2 + k};\n"
      "  end\n"
      "endmodule\n",
      f, "s");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), (uint64_t{1} << 32U) | 3U);
}

TEST(StructPatternSimulation, MemberValueCoercedToMemberWidth) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = pair_t'{a: 16'hABCD, b: 8'h5A};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xCD5Au);
}

TEST(StructPatternSimulation, PositionalMemberValueCoercedToMemberWidth) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = pair_t'{16'h1234, 4'h5};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x3405u);
}

TEST(StructPatternSimulation, NamedMemberValueEvaluatesExpression) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  int k;\n"
      "  initial begin\n"
      "    k = 5;\n"
      "    p = pair_t'{a: k + 1, b: 8'h02};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x0602u);
}

TEST(StructPatternSimulation, ThreeTierPrecedence) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed {\n"
      "    byte a;\n"
      "    byte b;\n"
      "    logic [7:0] c;\n"
      "  } s_t;\n"
      "  s_t s;\n"
      "  initial begin\n"
      "    s = s_t'{a: 8'd1, byte: 8'd2, default: 8'd3};\n"
      "  end\n"
      "endmodule\n",
      f, "s");
  ASSERT_NE(var, nullptr);

  uint64_t expected = (uint64_t{1} << 16U) | (uint64_t{2} << 8U) | 3U;
  EXPECT_EQ(var->value.ToUint64(), expected);
}

TEST(StructPatternSimulation, TypeKeyMultipleFieldsPipeline) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed {\n"
      "    int a;\n"
      "    int b;\n"
      "  } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = pair_t'{int: 32'd42};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), (uint64_t{42} << 32U) | 42U);
}

TEST(StructPatternSimulation, ALogicKeyLeavesVectorMembersToTheDefault) {
  const char* src =
      "module t;\n"
      "  typedef logic [7:0] byte_t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p, q;\n"
      "  initial begin\n"
      "    p = pair_t'{logic: 8'hCD, default: 0};\n"
      "    q = pair_t'{byte_t: 8'hCD};\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "p"), 0u);
  EXPECT_EQ(RunAndGet(src, "q"), 0xCDCDu);
}

TEST(StructPatternSimulation, DefaultKeyRecursesIntoNestedStruct) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] b; logic [7:0] c; } bc_t;\n"
      "  typedef struct packed {\n"
      "    logic [7:0] a;\n"
      "    bc_t bc;\n"
      "  } d_t;\n"
      "  d_t d;\n"
      "  initial begin\n"
      "    d = '{default: 8'hAB};\n"
      "  end\n"
      "endmodule\n",
      f, "d");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABABABu);
}

TEST(StructPatternSimulation, TypeKeyLastValueWinsPipeline) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { byte a; byte b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = pair_t'{byte: 8'h11, byte: 8'h22};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x2222u);
}

TEST(StructPatternSimulation, ReplicationInStructContext) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = '{2{8'hAB}};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABABu);
}

TEST(StructPatternSimulation,
     NestedPositionalPatternIsPlacedByTheMembersLayout) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { int a; int b; } pair_t;\n"
      "  typedef struct packed { pair_t p; int c; } outer_t;\n"
      "  outer_t s;\n"
      "  int y;\n"
      "  initial begin\n"
      "    s = '{'{b: 2, a: 1}, 3};\n"
      "    y = s.p.a * 100 + s.p.b * 10 + s.c;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(var->value.ToUint64(), 123u);
}

TEST(StructPatternSimulation, NestedKeyedPatternIsPlacedByTheMembersLayout) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { int a; int b; } pair_t;\n"
      "  typedef struct packed { pair_t p; int c; } outer_t;\n"
      "  outer_t s;\n"
      "  int y;\n"
      "  initial begin\n"
      "    s = '{p: '{8'd1, 8'd2}, c: 3};\n"
      "    y = s.p.a * 100 + s.p.b * 10 + s.c;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(var->value.ToUint64(), 123u);
}

TEST(StructPatternSimulation,
     KeyedPatternInitializesAssociativeArrayOfStructs) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef enum {ON, OFF} switch_e;\n"
      "  typedef struct {switch_e sw; string s;} pair_t;\n"
      "  typedef struct {int a; int b;} ab_t;\n"
      "  pair_t va[int] = '{10:'{OFF, \"switch10\"}, 20:'{ON, \"switch20\"}};\n"
      "  ab_t vb[int] = '{1:'{5, 6}, 2:'{7, 8}};\n"
      "  initial $display(\"%0d %0d %0d %0d %0d\", va.num(), vb.num(),\n"
      "                   vb[1].a, vb[2].b, va.exists(20));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "2 2 5 8 1\n");
}

TEST(StructAssignmentPatternRun, AnItemFillsADynamicArrayMember) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { int a; byte data[]; } h_t;\n"
      "module t;\n"
      "  h_t z, y;\n"
      "  initial begin\n"
      "    z = '{a: 3, data: '{7, 8, 9}};\n"
      "    y = '{4, '{5, 6}};\n"
      "    $display(\"%0d %0d %0d | %0d %0d %0d\", z.a, z.data.size(),\n"
      "             z.data[2], y.a, y.data.size(), y.data[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "3 3 9 | 4 2 6\n");
}

TEST(StructPatternSimulation, DefaultKeyGivesAStringMemberTheString) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct {int n; string s;} pair_t;\n"
      "  typedef struct {string t;} in_t;\n"
      "  typedef struct {int n; in_t in;} out_t;\n"
      "  pair_t first, p;\n"
      "  out_t o;\n"
      "  initial begin\n"
      "    first.s = \"first\";\n"
      "    p = '{default: \"hi\"};\n"
      "    o = '{n: 4, default: \"ok\"};\n"
      "    $display(\"%0d [%s] %0d [%s]\", p.n, p.s, o.n, o.in.t);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "26729 [hi] 4 [ok]\n");
}

TEST(StructPatternSimulation, MemberKeyPatternGivesEachStringElementItsText) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct {string v [2];} names_t;\n"
      "  names_t m;\n"
      "  initial begin\n"
      "    m = '{v: '{\"abcdefghij\", \"xy\"}};\n"
      "    $display(\"[%s] [%s]\", m.v[0], m.v[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "[abcdefghij] [xy]\n");
}

TEST(StructPatternSimulation,
     TypeAndDefaultKeysFillEachElementOfAnArrayMember) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct {int a [2]; string v [2];} rec_t;\n"
      "  rec_t r;\n"
      "  initial begin\n"
      "    r = '{default: 5, string: \"z\"};\n"
      "    $display(\"%0d %0d [%s] [%s]\", r.a[0], r.a[1], r.v[0], r.v[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "5 5 [z] [z]\n");
}

TEST(StructPatternSim, ATypeKeyReachesTheMembersOfANestedStructure) {
  const char* src =
      "module t;\n"
      "  struct packed { int A; struct packed { int B, C; } BC; } s;\n"
      "  int a, b, c;\n"
      "  initial begin\n"
      "    s = '{int: 5, default: 0};\n"
      "    a = s.A; b = s.BC.B; c = s.BC.C;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a"), 5u);
  EXPECT_EQ(RunAndGet(src, "b"), 5u);
  EXPECT_EQ(RunAndGet(src, "c"), 5u);
}

TEST(StructPatternSim, ADefaultOfAMembersOwnTypeIsAssignedWhole) {
  const char* src =
      "typedef struct packed { logic [7:0] a, b; } pair_t;\n"
      "typedef struct packed { logic [7:0] c, d; } other_t;\n"
      "module t;\n"
      "  pair_t pv = '{8'h12, 8'h34};\n"
      "  int k = 7;\n"
      "  struct packed { pair_t p; other_t o; int x; } s;\n"
      "  struct packed { pair_t p; int x; } s2;\n"
      "  logic [15:0] sp, so, s2p;\n"
      "  initial begin\n"
      "    s = '{default: pv};\n"
      "    s2 = '{default: k};\n"
      "    sp = s.p; so = s.o; s2p = s2.p;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "sp"), 0x1234u);
  EXPECT_EQ(RunAndGet(src, "so"), 0x3434u);
  EXPECT_EQ(RunAndGet(src, "s2p"), 0x0707u);
}

TEST(StructPatternSim, ATypedefKeySetsTheMembersOfItsType) {
  const char* src =
      "typedef logic [7:0] byte_t;\n"
      "module t;\n"
      "  struct packed { byte_t a, b; } s;\n"
      "  struct packed { logic [7:0] c; int d; } u;\n"
      "  initial begin\n"
      "    s = '{byte_t: 8'h1};\n"
      "    u = '{byte_t: 8'h7, default: 0};\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "s"), 0x0101u);
  EXPECT_EQ(RunAndGet(src, "u"), uint64_t{0x07} << 32U);
}

TEST(StructPatternSim, AnIntKeyMatchesASignedBitVectorOfItsRange) {
  const char* src =
      "module t;\n"
      "  struct packed { bit signed [31:0] a; bit [31:0] b; } s;\n"
      "  initial s = '{int: 5, default: 0};\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "s"), uint64_t{5} << 32U);
}

TEST(StructPatternSim, ATypeKeyMatchesOnlyAMemberOfItsPackedBounds) {
  const char* src =
      "typedef logic [7:0] byte_t;\n"
      "module t;\n"
      "  struct packed { logic [8:1] a; logic [1:0][3:0] b; logic [7:0] c; } "
      "s;\n"
      "  initial s = '{byte_t: 8'h5A, default: 0};\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "s"), 0x5Au);
}

TEST(StructPatternSim, AnElementTypeKeyDoesNotSetADynamicArrayMember) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { longint a; longint d[]; } h_t;\n"
      "module t;\n"
      "  h_t z;\n"
      "  initial begin\n"
      "    z = '{longint: 5, default: 0};\n"
      "    $display(\"%0d %0d\", z.a, z.d.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5 0\n");
}

TEST(StructPatternSim, AStructureTypeKeySetsOnlyAMemberOfThatType) {
  const char* src =
      "typedef struct packed { logic [7:0] a, b; } pair_t;\n"
      "module t;\n"
      "  pair_t pv = '{8'h12, 8'h34};\n"
      "  struct packed { pair_t p; shortint x; } s;\n"
      "  initial s = '{pair_t: pv, default: 0};\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "s"), 0x12340000u);
}

TEST(StructPatternSim, AKeyedPatternSetsAProceduralVariableByItsKeys) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { int a; logic [7:0] b; } s_t;\n"
      "module t;\n"
      "  function automatic int fa();\n"
      "    s_t v = '{b: 8'h6, a: 7};\n"
      "    return v.a * 100 + v.b;\n"
      "  endfunction\n"
      "  function int fs();\n"
      "    static s_t v = '{b: 8'h2, default: 3};\n"
      "    return v.a * 100 + v.b;\n"
      "  endfunction\n"
      "  task automatic tk(output int r);\n"
      "    s_t v = '{b: 8'h4, int: 9};\n"
      "    r = v.a * 100 + v.b;\n"
      "  endtask\n"
      "  initial begin : blk\n"
      "    automatic s_t v = '{b: 8'h1, a: 5};\n"
      "    static struct { int a; logic [7:0] b; } u = '{b: 8'h3, a: 4};\n"
      "    int r;\n"
      "    tk(r);\n"
      "    $display(\"%0d %0d %0d %0d %0d\", fa(), fs(), r, v.a * 100 + v.b,\n"
      "             u.a * 100 + u.b);\n"
      "    fork\n"
      "      begin\n"
      "        automatic s_t w = '{b: 8'h8, a: 2};\n"
      "        $display(\"%0d\", w.a * 100 + w.b);\n"
      "      end\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "706 302 904 501 403\n208\n");
}

TEST(StructPatternSim, ATopLevelMemberKeyLeavesANestedNamesakeToTheDefault) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { int x; struct { int x; int y; } s; } "
                 "st;\n"
                 "  st v;\n"
                 "  initial begin\n"
                 "    v = '{x: 5, default: 9};\n"
                 "    $display(\"%0d %0d %0d\", v.x, v.s.x, v.s.y);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5 9 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr const char* kEntryDeclarations =
    "typedef struct {int a; int b;} u_t;\n"
    "package pk; u_t pa [int]; endpackage\n"
    "module t;\n"
    "  class C;\n"
    "    u_t h [string];\n"
    "    static u_t st [int];\n"
    "    function void put(); h[\"k\"] = '{b: 6, a: 5}; endfunction\n"
    "  endclass\n"
    "  u_t ua [int], n [string][int], r;\n"
    "  struct {u_t m [int];} s;\n"
    "  C c = new;\n";

TEST(StructPatternSim, APatternForAnAssociativeEntryIsPlacedByItsMembers) {
  for (std::string_view entry : {"ua[1]", "pk::pa[1]", "s.m[1]", "n[\"k\"][1]",
                                 "c.h[\"j\"]", "C::st[1]"}) {
    const std::string kSrc = std::string(kEntryDeclarations)
                                 .append("  initial begin\n    ")
                                 .append(entry)
                                 .append(" = '{b: 6, a: 5};\n    r = ")
                                 .append(entry)
                                 .append(
                                     ";\n"
                                     "    $display(\"%0d %0d\", r.a, r.b);\n"
                                     "  end\n"
                                     "endmodule\n");
    SCOPED_TRACE(kSrc);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), "5 6\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(StructPatternSim, AMethodsPatternForAnEntryIsPlacedByItsMembers) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kEntryDeclarations)
                           .append("  initial begin\n"
                                   "    c.put(); r = c.h[\"k\"];\n"
                                   "    $write(\"%0d %0d \", r.a, r.b);\n"
                                   "    ua[2] = '{default: 9};\n"
                                   "    ua[3] = u_t'{b: 12, a: 11};\n"
                                   "    r = ua[2]; $write(\"%0d %0d \", r.a, "
                                   "r.b);\n"
                                   "    r = ua[3]; $display(\"%0d %0d\", r.a, "
                                   "r.b);\n"
                                   "  end\n"
                                   "endmodule\n"),
                       f),
            "5 6 9 9 11 12\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructPatternSim, APatternForAPackedElementKeepsItsOwnBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef struct packed {logic [3:0] a; logic [3:0] b;} p_t;\n"
          "  p_t [1:0] pa [int];\n"
          "  logic [3:0] n [int];\n"
          "  logic [1:0][3:0] v;\n"
          "  logic [1:0][1:0][3:0] w;\n"
          "  initial begin\n"
          "    pa[1] = '{8'h12, 8'h34}; n[1] = '{1'b1, 1'b0, 1'b1, 1'b1};\n"
          "    v = '0; v[1] = '{1'b1, 1'b0, 1'b1, 1'b1};\n"
          "    w = '0; w[1][0] = '{1'b0, 1'b1, 1'b1, 1'b1};\n"
          "    $display(\"%h %h %h %h\", pa[1], n[1], v, w);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1234 b b0 0700\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructPatternSim, ALiteralsPatternForAPackedElementKeepsItsOwnBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct packed {logic [3:0] a; logic [3:0] b;} p_t;\n"
          "typedef union packed {logic [7:0] w; logic [1:0][3:0] n;} pu_t;\n"
          "package pk;\n"
          "  p_t [1:0] kept [int] = '{1: '{8'h12, 8'h34}};\n"
          "endpackage\n"
          "module t;\n"
          "  class C;\n"
          "    p_t [1:0] h [int] = '{1: '{8'h56, 8'h78}};\n"
          "    function void put(); h[2] = '{8'h9A, 8'hBC}; endfunction\n"
          "  endclass\n"
          "  typedef p_t [1:0] pp_t;\n"
          "  p_t [1:0] pa [int] = '{1: '{8'hDE, 8'hF1},\n"
          "                         default: pp_t'{8'h23, 8'h45}};\n"
          "  p_t one [int] = '{1: '{b: 4'h7, a: 4'h6}};\n"
          "  pu_t [1:0] ua [int] = '{1: '{8'h89, 8'hAB}};\n"
          "  C c = new;\n"
          "  initial begin\n"
          "    c.put(); pk::kept[2] = '{8'hCD, 8'hEF};\n"
          "    ua[2] = '{8'h31, 8'h42}; one[2] = '{b: 4'h5, a: 4'h8};\n"
          "    $display(\"%h %h %h %h\", pk::kept[1], pk::kept[2], c.h[1], "
          "c.h[2]);\n"
          "    $display(\"%h %h %h %h\", pa[1], pa[9], ua[1], ua[2]);\n"
          "    $display(\"%h %h\", one[1], one[2]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1234 cdef 5678 9abc\ndef1 2345 89ab 3142\n67 85\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentPatternSim, AnUntypedPatternFillsEveryFieldOfAStructureMember) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct { bit [4:0] reg1, reg2, regd; } S;\n"
          "typedef struct packed { bit [4:0] reg1, reg2, regd; } P;\n"
          "typedef struct { S a; int z; } T;\n"
          "typedef struct { T b; } TT;\n"
          "typedef union { P a; int z; } U;\n"
          "typedef union tagged { P Add; int Other; } UT;\n"
          "typedef union tagged packed { P Add; bit [14:0] Other; } UTP;\n"
          "class C; T t; endclass\n"
          "module m;\n"
          "  T t, tn; TT tt; U u; UT ut; UTP up; S sa [2]; C h;\n"
          "  initial begin\n"
          "    t.a = '{19, 4, 3}; $write(\"%0d %0d %0d \", t.a.reg1, t.a.reg2, "
          "t.a.regd);\n"
          "    t.a = '{reg1:18, reg2:5, regd:2};\n"
          "    $write(\"%0d %0d %0d \", t.a.reg1, t.a.reg2, t.a.regd);\n"
          "    t.a = '{default:7}; $display(\"%0d %0d %0d\", t.a.reg1, "
          "t.a.reg2, "
          "t.a.regd);\n"
          "    tt.b.a = '{19, 4, 3};\n"
          "    $write(\"%0d %0d %0d \", tt.b.a.reg1, tt.b.a.reg2, "
          "tt.b.a.regd);\n"
          "    u.a = '{19, 4, 3}; $write(\"%0d %0d %0d \", u.a.reg1, u.a.reg2, "
          "u.a.regd);\n"
          "    ut = tagged Add 0; ut.Add = '{19, 4, 3};\n"
          "    $write(\"%0d %0d %0d \", ut.Add.reg1, ut.Add.reg2, "
          "ut.Add.regd);\n"
          "    up = tagged Add 0; up.Add = '{19, 4, 3};\n"
          "    $display(\"%0d %0d %0d\", up.Add.reg1, up.Add.reg2, "
          "up.Add.regd);\n"
          "    h = new; h.t.a = '{19, 4, 3};\n"
          "    $write(\"%0d %0d %0d \", h.t.a.reg1, h.t.a.reg2, h.t.a.regd);\n"
          "    tn.a <= '{19, 4, 3};\n"
          "    #1 $display(\"%0d %0d %0d\", tn.a.reg1, tn.a.reg2, tn.a.regd);\n"
          "    ut.Add = P'{17, 6, 1};\n"
          "    $write(\"%0d %0d %0d \", ut.Add.reg1, ut.Add.reg2, "
          "ut.Add.regd);\n"
          "    t = '{'{16, 8, 4}, 5};\n"
          "    $write(\"%0d %0d %0d %0d \", t.a.reg1, t.a.reg2, t.a.regd, "
          "t.z);\n"
          "    sa[1] = '{15, 9, 6};\n"
          "    $display(\"%0d %0d %0d\", sa[1].reg1, sa[1].reg2, sa[1].regd);\n"
          "  end\n"
          "endmodule\n",
          f),
      "19 4 3 18 5 2 7 7 7\n19 4 3 19 4 3 19 4 3 19 4 3\n19 4 3 19 4 3\n"
      "17 6 1 16 8 4 5 15 9 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kScopedKeyTypes =
    "package pk;\n"
    "  typedef int word_t;\n"
    "  typedef byte tiny_t;\n"
    "endpackage\n"
    "typedef int uword_t;\n"
    "class C;\n"
    "  typedef int cword_t;\n"
    "endclass\n";

std::string ScopedKeyStructs(bool assigned) {
  const char* const kPatterns[] = {"'{pk::word_t: 5, default: 0}",
                                   "'{$unit::uword_t: 6, default: 1}",
                                   "'{C::cword_t: 7, pk::tiny_t: 2}"};
  const char* const kNames[] = {"x", "y", "z"};
  std::string decls =
      "module t;\n"
      "  typedef byte uword_t;\n"
      "  typedef struct { int a; byte b; } s_t;\n";
  std::string body = "  initial begin\n";
  for (int i = 0; i < 3; ++i) {
    decls += std::string("  s_t ") + kNames[i];
    if (!assigned) decls += std::string(" = ") + kPatterns[i];
    decls += ";\n";
    if (assigned) {
      body += std::string("    ") + kNames[i] + " = " + kPatterns[i] + ";\n";
    }
  }
  return std::string(kScopedKeyTypes) + decls + body +
         "    $display(\"%0d %0d %0d %0d %0d %0d\", x.a, x.b, y.a, y.b, z.a,\n"
         "             z.b);\n"
         "  end\n"
         "endmodule\n";
}

TEST(StructPatternSimulation, AScopedTypeKeyFillsTheMembersOfItsType) {
  for (bool assigned : {false, true}) {
    SimFixture f;
    const std::string kSrc = ScopedKeyStructs(assigned);
    EXPECT_EQ(RunCapture(kSrc, f), "5 0 6 1 7 2\n") << kSrc;
    EXPECT_FALSE(f.has_errors) << kSrc;
  }
}

TEST(StructPatternSimulation, ANamedPatternFillsTheQueueElementItIsAssigned) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int a; int b; } s_t;\n"
                       "  s_t q [$];\n"
                       "  initial begin\n"
                       "    q.push_back('{1, 2});\n"
                       "    q[0] = '{b:9, a:7};\n"
                       "    $display(\"%0d %0d\", q[0].a, q[0].b);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7 9\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StructPatternSim, ARealKeySetsRealAndRealtimeAlike) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef realtime rt_t;\n"
                 "typedef struct { real r; realtime t; shortreal s; int i; }\n"
                 "    m_t;\n"
                 "module t;\n"
                 "  m_t a, b, c;\n"
                 "  real ra [2];\n"
                 "  realtime rb [2] = '{real: 2.5, default: 1.0};\n"
                 "  initial begin\n"
                 "    a = '{real: 1.5, shortreal: 4.0, default: 7};\n"
                 "    b = '{realtime: 1.5, real: 2.5, default: 7};\n"
                 "    c = '{rt_t: 3.5, default: 7};\n"
                 "    ra = '{realtime: 3.5, default: 1.0};\n"
                 "    $display(\"%g %g %g %0d\", a.r, a.t, a.s, a.i);\n"
                 "    $display(\"%g %g %g %0d\", b.r, b.t, b.s, b.i);\n"
                 "    $display(\"%g %g %g %0d\", c.r, c.t, c.s, c.i);\n"
                 "    $display(\"%g %g %g %g\", ra[0], ra[1], rb[0], rb[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1.5 1.5 4 7\n2.5 2.5 7 7\n3.5 3.5 7 7\n3.5 3.5 2.5 2.5\n");
}

TEST(StructPatternSim, ATypeKeyMatchesNoMemberWhoseRangeEndsElsewhere) {
  EXPECT_EQ(RunAndGet("typedef logic [7:0] byte_t;\n"
                      "module t;\n"
                      "  struct packed { logic [7:14] a; byte_t b; } s;\n"
                      "  initial s = '{byte_t: 8'h5A, default: 8'h3};\n"
                      "endmodule\n",
                      "s"),
            0x035Au);
}

struct MemberArrayItem {
  std::string how;
  std::string declared;
  std::string pattern;
};

void ExpectArrayMemberFilled(const MemberArrayItem& item) {
  SCOPED_TRACE(item.how);
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  typedef string pair_t [2];\n"
                "  typedef struct { string v [2]; int n; } s_t;\n"
                "  s_t s;\n"
                "  string from [2] = '{\"a\", \"longer than eight\"};\n" +
                    item.declared + "  initial begin\n    s = " + item.pattern +
                    ";\n"
                    "    $display(\"[%s] [%s] %0d\", s.v[0], s.v[1], s.n);\n"
                    "  end\n"
                    "endmodule\n",
                f),
            "[a] [longer than eight] 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructPatternSimulation, AnItemFillsAnArrayMemberFromAnyArray) {
  ExpectArrayMemberFilled(
      {.how = "an array", .declared = "", .pattern = "'{from, 7}"});
  ExpectArrayMemberFilled({.how = "an array under the member's name",
                           .declared = "",
                           .pattern = "'{n: 7, v: from}"});
  ExpectArrayMemberFilled({.how = "a queue",
                           .declared = "  string q [$] = {\"a\", \"longer than "
                                       "eight\"};\n",
                           .pattern = "'{q, 7}"});
  ExpectArrayMemberFilled({.how = "a concatenation",
                           .declared = "",
                           .pattern = "'{{\"a\", from[1]}, 7}"});
  ExpectArrayMemberFilled({.how = "a pattern with keys",
                           .declared = "",
                           .pattern = "'{'{1: from[1], default: \"a\"}, 7}"});
  ExpectArrayMemberFilled({.how = "a pattern of a named type",
                           .declared = "",
                           .pattern = "'{pair_t'{\"a\", from[1]}, 7}"});
  ExpectArrayMemberFilled({.how = "a function's array",
                           .declared = "  function automatic pair_t f();\n"
                                       "    return from;\n"
                                       "  endfunction\n",
                           .pattern = "'{f(), 7}"});
}

TEST(StructPatternSimulation, AQueueOfAnotherSizeIsReportedForAnArrayMember) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef struct { int v [2]; int n; } s_t;\n"
      "  s_t s;\n"
      "  int q [$] = {1, 2, 3};\n"
      "  initial begin\n"
      "    s = '{q, 7};\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 6, "7.6"));
}

TEST(StructPatternSimulation, AnItemFillsAMemberOfRowsAndOneOfStructures) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { string t; int k; } e_t;\n"
                 "  struct { string m [2][2]; e_t e [2]; int n; } s;\n"
                 "  initial begin\n"
                 "    s = '{'{'{\"a\", \"b\"}, '{\"c\", \"longer than "
                 "eight\"}},\n"
                 "          '{'{\"d\", 1}, '{\"another long one\", 2}}, "
                 "7};\n"
                 "    $display(\"%s %s %s %s\", s.m[0][0], s.m[0][1], "
                 "s.m[1][0], s.m[1][1]);\n"
                 "    $display(\"%s %0d %s %0d %0d\", s.e[0].t, s.e[0].k, "
                 "s.e[1].t, s.e[1].k, s.n);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "a b c longer than eight\n"
      "d 1 another long one 2 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
