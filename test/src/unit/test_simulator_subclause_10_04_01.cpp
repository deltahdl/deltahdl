#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(BlockingAssignSim, BlockingOverwriteInOrder) {
  auto result = RunAndGet(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd100;\n"
      "    x = 8'd200;\n"
      "  end\n"
      "endmodule\n",
      "x");
  EXPECT_EQ(result, 200u);
}

TEST(BlockingAssignSim, EightBitAssignPreservesWidth) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] val;\n"
      "  initial begin\n"
      "    val = 8'hAB;\n"
      "  end\n"
      "endmodule\n",
      f, "val");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 8u);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
}

TEST(BlockingAssignSim, ParallelBlockDoesNotPreventExecution) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int a, b, c;\n"
      "  initial begin\n"
      "    fork\n"
      "      begin a = 1; b = a + 1; end\n"
      "      c = 99;\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 1u}, {"b", 2u}, {"c", 99u}});
}

TEST(BlockingAssignSim, SelfAssignmentPreservesValue) {
  auto result = RunAndGet(
      "module t;\n"
      "  int x;\n"
      "  initial begin\n"
      "    x = 42;\n"
      "    x = x;\n"
      "  end\n"
      "endmodule\n",
      "x");
  EXPECT_EQ(result, 42u);
}

TEST(BlockingAssignSim, IntraAssignmentDelayEvaluatesLvalueAfterDelay) {
  SimFixture f;
  auto* arr1 = RunAndFindVar(
      "module t;\n"
      "  int arr [0:3];\n"
      "  int idx;\n"
      "  initial begin\n"
      "    arr[0] = 0; arr[1] = 0; arr[2] = 0; arr[3] = 0;\n"
      "    idx = 1;\n"
      "    arr[idx] = #5 99;\n"
      "  end\n"
      "  initial begin\n"
      "    #2 idx = 3;\n"
      "  end\n"
      "endmodule\n",
      f, "arr[1]");
  ASSERT_NE(arr1, nullptr);
  auto* arr3 = f.ctx.FindVariable("arr[3]");
  ASSERT_NE(arr3, nullptr);
  EXPECT_EQ(arr1->value.ToUint64(), 0u);
  EXPECT_EQ(arr3->value.ToUint64(), 99u);
}

TEST(BlockingAssignSim,
     NegativeIntraAssignmentDelayReinterpretedAsTimeVariable) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int d;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    d = -1;\n"
      "    x = #d 8'd42;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
  EXPECT_EQ(f.ctx.CurrentTime().ticks, ~uint64_t{0});
}

TEST(BlockingAssignSim, MultibitUnknownIntraAssignmentDelayTreatedAsZero) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd1;\n"
      "    x = #(4'b10xx) 8'd2;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
  EXPECT_EQ(f.ctx.CurrentTime().ticks, 0u);
}

TEST(BlockingAssignSim, StructMemberLhsWritesComposeFullStruct) {
  auto result = RunAndGet(
      "module t;\n"
      "  typedef struct packed { logic [7:0] hi; logic [7:0] lo; } w_t;\n"
      "  w_t s;\n"
      "  initial begin\n"
      "    s.hi = 8'hAB;\n"
      "    s.lo = 8'hCD;\n"
      "  end\n"
      "endmodule\n",
      "s");
  EXPECT_EQ(result, 0xABCDu);
}

TEST(BlockingAssignSim, TwoStateTargetCoercionLeavesSourceUnknownBitsIntact) {
  SimFixture f;
  auto* src_var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  bit [7:0] y;\n"
      "  initial begin\n"
      "    x = 8'b1010xxxx;\n"
      "    y = x;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(src_var, nullptr);
  auto* dst_var = f.ctx.FindVariable("y");
  ASSERT_NE(dst_var, nullptr);
  EXPECT_EQ(src_var->value.words[0].aval & 0xFFu, 0xAFu);
  EXPECT_EQ(src_var->value.words[0].bval & 0xFFu, 0x0Fu);
  EXPECT_EQ(dst_var->value.words[0].aval & 0xFFu, 0xA0u);
  EXPECT_EQ(dst_var->value.words[0].bval & 0xFFu, 0x00u);
}

TEST(BlockingAssignSim, PackedMemberDepositOnCopyLeavesSourceIntact) {
  SimFixture f;
  auto* whole = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } p_t;\n"
      "  p_t s;\n"
      "  p_t d;\n"
      "  initial begin\n"
      "    s.a = 8'hA5;\n"
      "    s.b = 8'h3C;\n"
      "    d = s;\n"
      "    d.b = 8'h00;\n"
      "  end\n"
      "endmodule\n",
      f, "s");
  ASSERT_NE(whole, nullptr);
  auto* copy = f.ctx.FindVariable("d");
  ASSERT_NE(copy, nullptr);
  EXPECT_EQ(whole->value.ToUint64(), 0xA53Cu);
  EXPECT_EQ(copy->value.ToUint64(), 0xA500u);
}

TEST(BlockingAssignSim, BitSelectWriteOnCopyLeavesSourceIntact) {
  SimFixture f;
  auto* original = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] p;\n"
      "  logic [7:0] q;\n"
      "  initial begin\n"
      "    p = 8'hA5;\n"
      "    q = p;\n"
      "    q[0] = 1'b0;\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(original, nullptr);
  auto* selected = f.ctx.FindVariable("q");
  ASSERT_NE(selected, nullptr);
  EXPECT_EQ(original->value.ToUint64(), 0xA5u);
  EXPECT_EQ(selected->value.ToUint64(), 0xA4u);
}

TEST(BlockingAssignSim, DynamicArrayElementIndexEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int d[];\n"
      "  int j;\n"
      "  initial begin\n"
      "    d = new[4];\n"
      "    d[j++] = 7;\n"
      "    $display(\"%0d %0d %0d\", j, d[0], d[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 7 0\n");
}

TEST(BlockingAssignSim, QueueElementIndexEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int q[$];\n"
      "  int k;\n"
      "  initial begin\n"
      "    q = '{0, 0, 0, 0};\n"
      "    q[k++] = 7;\n"
      "    $display(\"%0d %0d %0d\", k, q[0], q[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 7 0\n");
}

TEST(BlockingAssignSim, AssocElementIndexEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int aa[int];\n"
      "  int m;\n"
      "  initial begin\n"
      "    aa[m++] = 7;\n"
      "    $display(\"%0d %0d %0d %0d\", m, aa.num(), aa.exists(0), aa[0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1 1 7\n");
}

TEST(BlockingAssignSim, PackedBitSelectIndexEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  int i;\n"
      "  initial begin\n"
      "    v = 8'h00;\n"
      "    v[i++] = 1'b1;\n"
      "    $display(\"%0d %b\", i, v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 00000001\n");
}

TEST(BlockingAssignSim, RefDynamicArrayFilledThroughPostIncrementIndex) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  function automatic void fill(ref int succ[]);\n"
      "    int idx;\n"
      "    succ = new[3];\n"
      "    foreach (succ[i]) succ[idx++] = i + 10;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    int d[];\n"
      "    fill(d);\n"
      "    $display(\"%0d %0d %0d %0d\", d.size(), d[0], d[1], d[2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "3 10 11 12\n");
}

TEST(BlockingAssignSim, ConcatQueueElementIndexEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  byte q[$];\n"
      "  byte b;\n"
      "  int k;\n"
      "  initial begin\n"
      "    q = '{0, 0};\n"
      "    {q[k++], b} = 16'h0703;\n"
      "    $display(\"%0d %0d %0d %0d\", k, q[0], q[1], b);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 7 0 3\n");
}

TEST(BlockingAssignSim, DelayedDynamicArrayElementIndexEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int d[];\n"
      "  int j;\n"
      "  initial begin\n"
      "    d = new[4];\n"
      "    d[j++] = #1 7;\n"
      "    $display(\"%0d %0d %0d\", j, d[0], d[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 7 0\n");
}

TEST(BlockingAssignSim, SelectsOfAPropertyByItsBareNameInAMethod) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  class C;\n"
      "    logic [7:0] v;\n"
      "    function void f();\n"
      "      v = 0; this.v[3] = 1; v[0] = 1; v[6:5] = 2'b11;\n"
      "    endfunction\n"
      "    function void g(); v = 0; v[7 -: 4] = 4'hB; endfunction\n"
      "  endclass\n"
      "  C h;\n"
      "  initial begin\n"
      "    h = new; h.f(); $display(\"%0d\", h.v);\n"
      "    h.g(); $display(\"%0d\", h.v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "105\n176\n");
}

TEST(BlockingAssignSim, SelectOfAPropertyByItsBareNameInAnOutOfBlockBody) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  class C;\n"
      "    logic [7:0] v;\n"
      "    extern function void f();\n"
      "  endclass\n"
      "  function void C::f(); v = 0; v[0] = 1; v[2 +: 2] = 2'b11; "
      "endfunction\n"
      "  C h;\n"
      "  initial begin h = new; h.f(); $display(\"%0d\", h.v); end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "13\n");
}

TEST(BlockingAssignSim, ConcatenationTargetHandsAPropertyItsSlice) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  class C; logic [3:0] p; endclass\n"
      "  C h; logic [1:0] c; logic [3:0] a[2];\n"
      "  initial begin\n"
      "    h = new;\n"
      "    {c, h.p, a[1]} = 10'b10_0101_0011;\n"
      "    $display(\"%0d %0d %0d\", c, h.p, a[1]);\n"
      "    {c, {a[1], h.p}} = 10'b01_1100_0110;\n"
      "    $display(\"%0d %0d %0d\", c, h.p, a[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 5 3\n1 6 12\n");
}

TEST(BlockingAssignSim, TaggedElementTargetIndexEvaluatedOnce) {
  EXPECT_EQ(
      RunAndGet("module t;\n"
                "  typedef union tagged { void Invalid; int Valid; } VInt;\n"
                "  VInt arr [4];\n"
                "  int i = 0;\n"
                "  int n;\n"
                "  function automatic VInt f();\n"
                "    return tagged Valid 4;\n"
                "  endfunction\n"
                "  initial begin\n"
                "    arr[i++] = tagged Valid 3;\n"
                "    arr[i++] = f();\n"
                "    n = i * 100 + arr[0].Valid * 10 + arr[1].Valid;\n"
                "  end\n"
                "endmodule\n",
                "n"),
      234u);
}

TEST(BlockingAssignSim,
     IntraAssignmentDelayWritesTheObjectTheHandleHoldsAfter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; int x; endclass\n"
                       "module t;\n"
                       "  C h, h1, h2;\n"
                       "  initial begin\n"
                       "    h1 = new; h2 = new; h = h1;\n"
                       "    fork h.x = #5 7; #2 h = h2; join\n"
                       "    $display(\"%0d %0d\", h1.x, h2.x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim,
     IntraAssignmentDelayWritesTheInstanceTheVirtualInterfaceHoldsAfter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface I; logic s = 0; endinterface\n"
                       "module t;\n"
                       "  I i1(), i2();\n"
                       "  virtual I v;\n"
                       "  initial begin\n"
                       "    v = i1;\n"
                       "    fork v.s = #5 1; #2 v = i2; join\n"
                       "    $display(\"%b %b\", i1.s, i2.s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim, IntraAssignmentEventEvaluatesEachLvalueWhenItFires) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; int x; endclass\n"
                       "interface I; logic s = 0; endinterface\n"
                       "module t;\n"
                       "  I i1(), i2();\n"
                       "  virtual I v;\n"
                       "  C h, h1, h2;\n"
                       "  int arr[4]; int idx;\n"
                       "  event e;\n"
                       "  initial begin\n"
                       "    h1 = new; h2 = new; h = h1; v = i1; idx = 0;\n"
                       "    fork\n"
                       "      arr[idx] = @(e) 99;\n"
                       "      h.x = @(e) 7;\n"
                       "      v.s = @(e) 1;\n"
                       "      begin #2 idx = 2; h = h2; v = i2; #1 ->e; end\n"
                       "    join\n"
                       "    #1 $display(\"%0d %0d %0d %0d %b %b\", arr[0], "
                       "arr[2], h1.x, h2.x,\n"
                       "                i1.s, i2.s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 99 0 7 0 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim,
     IntraAssignmentDelayEvaluatesAPropertyOrFormalLvalueAfterTheDelay) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C; int x;\n"
                 "  C h;\n"
                 "  task automatic t1(C o);\n"
                 "    h = o; fork h.x = #5 7; #2 h = this; join\n"
                 "  endtask\n"
                 "endclass\n"
                 "interface I; logic s = 0; endinterface\n"
                 "module t;\n"
                 "  I i1(), i2();\n"
                 "  C a, b; int arr[4];\n"
                 "  task automatic tk(ref int r[4], input int k,\n"
                 "                    input virtual I vv);\n"
                 "    fork r[k] = #5 9; vv.s = #5 1; begin #2 k = 3; vv = i2; "
                 "end join\n"
                 "  endtask\n"
                 "  initial begin\n"
                 "    a = new; b = new; b.t1(a);\n"
                 "    tk(arr, 1, i1);\n"
                 "    $display(\"%0d %0d %0d %0d %b %b\", a.x, b.x, arr[1], "
                 "arr[3], i1.s,\n"
                 "             i2.s);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 7 0 9 0 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim, NewOfADynamicArrayAndOfAHandleReachedThroughAScope) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk; class P; int v = 5; endclass P ph; "
                       "endpackage\n"
                       "class C; int x = 3; static C sh; C h;\n"
                       "  function void mk(); this.h = new; endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  C c; int d[];\n"
                       "  initial begin\n"
                       "    c = new; c.mk(); C::sh = new; pk::ph = new;\n"
                       "    d = new[3]; d[2] = 4; d = new[5](d);\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", c.h.x, C::sh.x, "
                       "pk::ph.v,\n"
                       "             d.size(), d[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 3 5 5 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim, EveryAssignmentOperatorAndIncrementForm) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a; logic signed [7:0] s;\n"
                       "  initial begin\n"
                       "    a = 10; a += 3; a -= 1; a *= 2; a /= 4; a %= 4;\n"
                       "    $display(\"%0d\", a);\n"
                       "    a = 12; a &= 10; a |= 1; a ^= 3; a <<= 2; a >>= "
                       "1;\n"
                       "    $display(\"%0d\", a);\n"
                       "    s = -8; s <<<= 1; $display(\"%0d\", s);\n"
                       "    s >>>= 2; $display(\"%0d\", s);\n"
                       "    a = 1; a++; ++a; a--; $display(\"%0d\", a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2\n20\n-16\n-4\n2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kMethodConcatClasses =
    "class K;\n"
    "  logic [63:0] a;\n"
    "  logic [63:0] c;\n"
    "  static logic [7:0] s;\n"
    "  function void cat(); {a, c} = '1; endfunction\n"
    "  function void cs(); {a, s} = 72'h12_3456_789A_BCDE_F0AB; endfunction\n"
    "endclass\n"
    "class E extends K;\n"
    "  function void ce(); {s, a} = 72'hC3_0000_0000_0000_0001; endfunction\n"
    "endclass\n";

constexpr std::string_view kMethodConcatRun =
    "  K k;\n"
    "  E e;\n"
    "  initial begin\n"
    "    k = new; k.a = 0; k.c = 0;\n"
    "    k.cat();\n"
    "    $display(\"%h %h\", k.a, k.c);\n"
    "    k.cs();\n"
    "    $display(\"%h %h\", k.a, K::s);\n"
    "    e = new; e.a = 0;\n"
    "    e.ce();\n"
    "    $display(\"%h %h\", e.a, K::s);\n";

TEST(BlockingAssignSim, AMethodsConcatenationTargetWritesThePropertiesItNames) {
  const std::string kClasses(kMethodConcatClasses);
  const std::string kPlaces[] = {
      kClasses + "module m;\n",
      "package pk;\n" + kClasses + "endpackage\nmodule m;\n  import pk::*;\n",
      "module m;\n" + kClasses,
  };
  const std::string kExpected =
      "ffffffffffffffff ffffffffffffffff\n"
      "123456789abcdef0 ab\n"
      "0000000000000001 c3\n";
  for (const std::string& place : kPlaces) {
    for (bool module_vars : {false, true}) {
      std::string source = place;
      if (module_vars)
        source += "  logic [31:0] a; logic [7:0] c; logic [15:0] s;\n";
      source += std::string(kMethodConcatRun);
      if (module_vars) source += "    $display(\"%h %h %h\", a, c, s);\n";
      source += "  end\nendmodule\n";
      SCOPED_TRACE(source);
      SimFixture f;
      EXPECT_EQ(RunCapture(source, f),
                module_vars ? kExpected + "xxxxxxxx xx xxxx\n" : kExpected);
      EXPECT_FALSE(f.diag.HasErrors());
    }
  }
}

TEST(BlockingAssignSim, AMemberOfAnElementIsWrittenWhereOneEvaluationNames) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; int m; } st_t;\n"
      "  st_t u [16];\n"
      "  st_t q [$];\n"
      "  st_t d [];\n"
      "  st_t a [int];\n"
      "  int i, calls;\n"
      "  function automatic int pick();\n"
      "    calls++;\n"
      "    return 3 * calls;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    d = new [16];\n"
      "    for (int k = 0; k < 16; k++) begin\n"
      "      u[k] = '{0, 0};\n"
      "      q.push_back('{0, 0});\n"
      "      d[k] = '{0, 0};\n"
      "      a[k] = '{0, 0};\n"
      "    end\n"
      "    i = 0; u[i++].n = 7; $display(\"%0d %0d\", i, u[0].n);\n"
      "    i = 0; q[i++].n = 7; $display(\"%0d %0d\", i, q[0].n);\n"
      "    i = 0; d[i++].n = 7; $display(\"%0d %0d\", i, d[0].n);\n"
      "    i = 0; a[i++].n = 7; $display(\"%0d %0d\", i, a[0].n);\n"
      "    calls = 0; u[pick()].n = 8; $display(\"%0d %0d\", calls, u[3].n);\n"
      "    calls = 0; q[pick()].n = 8; $display(\"%0d %0d\", calls, q[3].n);\n"
      "    calls = 0; d[pick()].n = 8; $display(\"%0d %0d\", calls, d[3].n);\n"
      "    calls = 0; a[pick()].n = 8; $display(\"%0d %0d\", calls, a[3].n);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "1 7\n"
            "1 7\n"
            "1 7\n"
            "1 7\n"
            "1 8\n"
            "1 8\n"
            "1 8\n"
            "1 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim,
     APropertyThroughAnElementIsWrittenWhereOneEvaluationNames) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; int m; } st_t;\n"
      "  class H;\n"
      "    int v;\n"
      "    string t;\n"
      "    H h;\n"
      "    st_t s;\n"
      "    int fx [4];\n"
      "    int ua [int];\n"
      "  endclass\n"
      "  H k [16];\n"
      "  H kq [$];\n"
      "  H ka [int];\n"
      "  H other;\n"
      "  int i, calls;\n"
      "  function automatic int pick();\n"
      "    calls++;\n"
      "    return 3 * calls;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    other = new;\n"
      "    for (int e = 0; e < 16; e++) begin\n"
      "      k[e] = new;\n"
      "      kq.push_back(null);\n"
      "      kq[e] = new;\n"
      "      ka[e] = new;\n"
      "    end\n"
      "    i = 0; k[i++].v = 7; $display(\"%0d %0d\", i, k[0].v);\n"
      "    i = 0; k[i++].t = \"ab\"; $display(\"%0d %s\", i, k[0].t);\n"
      "    i = 0; k[i++].h = other; $display(\"%0d %0d\", i, k[0].h == "
      "other);\n"
      "    i = 0; k[i++].s = '{4, 5}; $display(\"%0d %0d %0d\", i, k[0].s.n, "
      "k[0].s.m);\n"
      "    i = 0; k[i++].s.n = 6; $display(\"%0d %0d\", i, k[0].s.n);\n"
      "    i = 0; k[i++].fx[1] = 9; $display(\"%0d %0d\", i, k[0].fx[1]);\n"
      "    i = 0; k[i++].ua[1] = 3; $display(\"%0d %0d\", i, k[0].ua[1]);\n"
      "    calls = 0; kq[pick()].v = 7; $display(\"%0d %0d\", calls, "
      "kq[3].v);\n"
      "    calls = 0; kq[pick()].s.n = 6; $display(\"%0d %0d\", calls, "
      "kq[3].s.n);\n"
      "    calls = 0; kq[pick()].fx[1] = 9; $display(\"%0d %0d\", calls, "
      "kq[3].fx[1]);\n"
      "    calls = 0; ka[pick()].v = 7; $display(\"%0d %0d\", calls, "
      "ka[3].v);\n"
      "    calls = 0; ka[pick()].s.n = 6; $display(\"%0d %0d\", calls, "
      "ka[3].s.n);\n"
      "    calls = 0; ka[pick()].fx[1] = 9; $display(\"%0d %0d\", calls, "
      "ka[3].fx[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "1 7\n"
            "1 ab\n"
            "1 1\n"
            "1 4 5\n"
            "1 6\n"
            "1 9\n"
            "1 3\n"
            "1 7\n"
            "1 6\n"
            "1 9\n"
            "1 7\n"
            "1 6\n"
            "1 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim, IndicesOnBothSidesAreEachEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  class H;\n"
      "    int fx [8];\n"
      "  endclass\n"
      "  int aq [16][$];\n"
      "  H k [16];\n"
      "  int i, j, calls;\n"
      "  function automatic int pick();\n"
      "    calls++;\n"
      "    return 3 * calls;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    foreach (aq[e]) aq[e] = '{0, 0};\n"
      "    foreach (k[e]) k[e] = new;\n"
      "    i = 0; aq[i++][0] = 7; $display(\"%0d %0d %0d\", i, aq[0][0], "
      "aq[0][1]);\n"
      "    calls = 0; aq[pick()][0] = 8;\n"
      "    $display(\"%0d %0d %0d\", calls, aq[3][0], aq[3][1]);\n"
      "    i = 0; j = 0; k[i++].fx[j++] = 7; $display(\"%0d %0d %0d\", i, j, "
      "k[0].fx[0]);\n"
      "    calls = 0; j = 2; k[pick()].fx[j++] = 8;\n"
      "    $display(\"%0d %0d %0d\", calls, j, k[3].fx[2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "1 7 0\n"
            "1 8 0\n"
            "1 1 7\n"
            "1 3 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim, AnObjectIsMadeForTheElementOneEvaluationNames) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; int m; } st_t;\n"
      "  typedef class Node;\n"
      "  class H;\n"
      "    H h;\n"
      "    H a [2];\n"
      "    Node n;\n"
      "  endclass\n"
      "  H k [16];\n"
      "  st_t s [4];\n"
      "  int i, calls;\n"
      "  function automatic int own(int at);\n"
      "    calls++;\n"
      "    return at;\n"
      "  endfunction\n"
      "  class Node;\n"
      "    int depth;\n"
      "    function new(int d);\n"
      "      depth = d;\n"
      "      if (d < 3) k[own(d)].n = new(d + 1);\n"
      "    endfunction\n"
      "  endclass\n"
      "  Node root;\n"
      "  function automatic int down(int at);\n"
      "    if (at > 0) s[own(at)].n = down(at - 1);\n"
      "    return at * 10;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    foreach (k[e]) k[e] = new;\n"
      "    i = 0; k[i++].h = new;\n"
      "    $display(\"%0d %0d %0d\", i, k[0].h != null, k[1].h != null);\n"
      "    i = 0; k[i++].a[1] = new;\n"
      "    $display(\"%0d %0d %0d\", i, k[0].a[1] != null, k[1].a[1] != "
      "null);\n"
      "    calls = 0; root = new(0);\n"
      "    $display(\"%0d %0d %0d %0d\", calls, k[0].n.depth, k[1].n.depth, "
      "k[2].n.depth);\n"
      "    calls = 0; s[0].n = 0; void'(down(3));\n"
      "    $display(\"%0d %0d %0d %0d\", calls, s[3].n, s[2].n, s[1].n);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "1 1 0\n"
            "1 1 0\n"
            "3 1 2 3\n"
            "3 20 10 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim, AnIndexInASubroutinesBodyIsEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; int m; } st_t;\n"
      "  class H;\n"
      "    int v;\n"
      "    H h;\n"
      "  endclass\n"
      "  st_t s [16];\n"
      "  H k [16];\n"
      "  int i;\n"
      "  function automatic void put(int value);\n"
      "    s[i++].n = value;\n"
      "  endfunction\n"
      "  task automatic put_later(int value);\n"
      "    s[i++].m = value;\n"
      "  endtask\n"
      "  class P;\n"
      "    st_t own [16];\n"
      "    int at;\n"
      "    function void put(int value);\n"
      "      own[at++].n = value;\n"
      "    endfunction\n"
      "    static function void through(int value);\n"
      "      k[i++].v = value;\n"
      "    endfunction\n"
      "    function void make();\n"
      "      k[at++].h = new;\n"
      "    endfunction\n"
      "  endclass\n"
      "  P p;\n"
      "  initial begin\n"
      "    foreach (k[e]) k[e] = new;\n"
      "    p = new;\n"
      "    i = 0; put(7); $display(\"%0d %0d\", i, s[0].n);\n"
      "    i = 0; put_later(8); $display(\"%0d %0d\", i, s[0].m);\n"
      "    p.at = 0; p.put(5); $display(\"%0d %0d\", p.at, p.own[0].n);\n"
      "    i = 0; P::through(6); $display(\"%0d %0d\", i, k[0].v);\n"
      "    p.at = 0; p.make(); $display(\"%0d %0d\", p.at, k[0].h != null);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "1 7\n"
            "1 8\n"
            "1 5\n"
            "1 6\n"
            "1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim, AnIndexThatEndsTheTargetOrWaitsIsEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; int m; } st_t;\n"
      "  class H;\n"
      "    int v;\n"
      "    int fx [4];\n"
      "  endclass\n"
      "  int u [4];\n"
      "  st_t s [4];\n"
      "  H c [4];\n"
      "  H k [4];\n"
      "  int i;\n"
      "  initial begin\n"
      "    foreach (k[e]) k[e] = new;\n"
      "    i = 0; u[i++] = 7; $display(\"%0d %0d\", i, u[0]);\n"
      "    i = 0; s[i++] = '{1, 2}; $display(\"%0d %0d %0d\", i, s[0].n, "
      "s[0].m);\n"
      "    i = 0; c[i++] = new; $display(\"%0d %0d\", i, c[0] != null);\n"
      "    i = 0; k[3].fx[i++] = 7; $display(\"%0d %0d\", i, k[3].fx[0]);\n"
      "    i = 0; s[i++].n = #1 7; $display(\"%0d %0d\", i, s[0].n);\n"
      "    i = 0; k[i++].v = #1 7; $display(\"%0d %0d\", i, k[0].v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "1 7\n"
            "1 1 2\n"
            "1 1\n"
            "1 7\n"
            "1 7\n"
            "1 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(BlockingAssignSim, EveryKindOfPropertyThroughAQueueOrAnAssociativeArray) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; int m; } st_t;\n"
      "  class H;\n"
      "    string t;\n"
      "    H h;\n"
      "    st_t s;\n"
      "    int ua [int];\n"
      "  endclass\n"
      "  H kq [$];\n"
      "  H ka [int];\n"
      "  H other;\n"
      "  int i;\n"
      "  initial begin\n"
      "    other = new;\n"
      "    for (int e = 0; e < 16; e++) begin\n"
      "      kq.push_back(null);\n"
      "      kq[e] = new;\n"
      "      ka[e] = new;\n"
      "    end\n"
      "    i = 0; kq[i++].t = \"ab\"; $display(\"%0d %s\", i, kq[0].t);\n"
      "    i = 0; kq[i++].h = other; $display(\"%0d %0d\", i, kq[0].h == "
      "other);\n"
      "    i = 0; kq[i++].s = '{4, 5}; $display(\"%0d %0d %0d\", i, kq[0].s.n, "
      "kq[0].s.m);\n"
      "    i = 0; kq[i++].ua[1] = 3; $display(\"%0d %0d\", i, kq[0].ua[1]);\n"
      "    i = 0; ka[i++].t = \"cd\"; $display(\"%0d %s\", i, ka[0].t);\n"
      "    i = 0; ka[i++].h = other; $display(\"%0d %0d\", i, ka[0].h == "
      "other);\n"
      "    i = 0; ka[i++].s = '{6, 7}; $display(\"%0d %0d %0d\", i, ka[0].s.n, "
      "ka[0].s.m);\n"
      "    i = 0; ka[i++].ua[1] = 8; $display(\"%0d %0d\", i, ka[0].ua[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "1 ab\n"
            "1 1\n"
            "1 4 5\n"
            "1 3\n"
            "1 cd\n"
            "1 1\n"
            "1 6 7\n"
            "1 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
