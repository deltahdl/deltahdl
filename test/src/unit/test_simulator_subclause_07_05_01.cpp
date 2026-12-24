#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/sim_context_types.h"

using namespace delta;

namespace {

TEST(DynamicArrayNewSimulation, NewAllocatesWithSize) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[4];\n"
      "    result = d.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 4u);
}

TEST(DynamicArrayNewSimulation, NewDefaultInitializesElements) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[3];\n"
      "    result = d[0];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(DynamicArrayNewSimulation, NewZeroSizeCreatesEmpty) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[0];\n"
      "    result = d.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(DynamicArrayNewSimulation, NewWithInitCopiesElements) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[] = '{10, 20, 30};\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[3](src);\n"
      "    result = d[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(DynamicArrayNewSimulation, NewWithInitTruncates) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[] = '{10, 20, 30, 40};\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[2](src);\n"
      "    result = d.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 2u);
}

TEST(DynamicArrayNewSimulation, NewWithInitTruncatesKeepsLeadingElements) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[] = '{10, 20, 30, 40};\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[2](src);\n"
      "    result = d[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(DynamicArrayNewSimulation, NewWithInitPads) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[] = '{10, 20};\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[5](src);\n"
      "    result = d[3];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(DynamicArrayNewSimulation, NewWithInitPreservesOnPad) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[] = '{10, 20};\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[5](src);\n"
      "    result = d[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(DynamicArrayNewSimulation, SelfReferenceResize) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[] = '{1, 2, 3};\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[6](d);\n"
      "    result = d[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 3u);
}

TEST(DynamicArrayNewSimulation, SelfReferenceResizeNewSize) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[] = '{1, 2, 3};\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[6](d);\n"
      "    result = d.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 6u);
}

TEST(DynamicArrayNewSimulation, NewNegativeSizeIsError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int d[];\n"
      "  int n;\n"
      "  initial begin\n"
      "    n = -1;\n"
      "    d = new[n];\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "dynamic array new[] size is negative", 6,
                            "7.5.1"));
}

TEST(DynamicArrayNewSimulation, SelfReferenceResizePadZero) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[] = '{1, 2, 3};\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[6](d);\n"
      "    result = d[4];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(DynamicArrayNewSimulation, NewSizeFromParameter) {
  auto v = RunAndGet(
      "module t;\n"
      "  parameter int N = 3;\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[N];\n"
      "    result = d.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 3u);
}

TEST(DynamicArrayNewSimulation, NewNonIntElementTypeCopiesElements) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] src[] = '{8'hAA, 8'hBB, 8'hCC};\n"
      "  logic [7:0] d[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new[2](src);\n"
      "    result = d[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0xBBu);
}

TEST(DynamicArrayNewSimulation, DeclNewSizesArray) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[] = new[4];\n"
      "  int result;\n"
      "  initial result = d.size();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 4u);
}

TEST(DynamicArrayNewSimulation, DeclNewDefaultInitializesElements) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[] = new[4];\n"
      "  int result;\n"
      "  initial result = d[2];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(DynamicArrayNewSimulation, DeclNewWithInitCopiesElements) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[] = '{10, 20, 30};\n"
      "  int d[] = new[3](src);\n"
      "  int result;\n"
      "  initial result = d[1];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(DynamicArrayNewSimulation, DeclNewNegativeSizeIsError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int d[] = new[-1];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "dynamic array new[] size is negative", 2,
                            "7.5.1"));
}

TEST(DynamicArrayNewSimulation, ProceduralNegativeSizeNames7_5_1) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int d[];\n"
      "  int n;\n"
      "  initial begin\n"
      "    n = -3;\n"
      "    d = new[n];\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "dynamic array new[] size is negative", 6,
                            "7.5.1"));
}

TEST(DynamicArrayNewSimulation, DeclNegativeSizeNames7_5_1) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int d[] = new[-2];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "dynamic array new[] size is negative", 2,
                            "7.5.1"));
}

void ExpectDefaultElementsOwnWords(const QueueObject* q, size_t n) {
  ASSERT_NE(q, nullptr);
  ASSERT_EQ(q->elements.size(), n);
  for (size_t i = 0; i < n; ++i) {
    SCOPED_TRACE(testing::Message() << "element " << i);
    ASSERT_NE(q->elements[i].words, nullptr);
    EXPECT_EQ(q->elements[i].ToUint64(), 0u);
    for (size_t j = 0; j < i; ++j)
      EXPECT_NE(q->elements[i].words, q->elements[j].words)
          << "shares a buffer with element " << j;
  }
}

void ExpectElementsCopiedOwningWords(const QueueObject* src,
                                     const QueueObject* dst,
                                     const std::vector<uint64_t>& expected) {
  ASSERT_NE(src, nullptr);
  ASSERT_NE(dst, nullptr);
  ASSERT_EQ(src->elements.size(), expected.size());
  ASSERT_EQ(dst->elements.size(), expected.size());
  for (size_t i = 0; i < expected.size(); ++i) {
    SCOPED_TRACE(testing::Message() << "element " << i);
    ASSERT_NO_FATAL_FAILURE(
        ExpectOwnWordsCopy(src->elements[i], dst->elements[i]));
    EXPECT_EQ(dst->elements[i].ToUint64(), expected[i]);
  }
}

TEST(DynamicArrayNewSimulation, NewWithoutInitGivesEachElementItsOwnWords) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int d[];\n"
      "  initial d = new[3];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  LowerAndRun(design, f);
  ASSERT_NO_FATAL_FAILURE(
      ExpectDefaultElementsOwnWords(f.ctx.FindQueue("d"), 3u));
}

TEST(DynamicArrayNewSimulation, NewWithInitGivesDestinationItsOwnWords) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int s[];\n"
      "  int d[];\n"
      "  initial begin\n"
      "    s = new[2];\n"
      "    s[0] = 32'h1234_5678;\n"
      "    s[1] = 32'h0BAD_F00D;\n"
      "    d = new[2](s);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  LowerAndRun(design, f);
  ASSERT_NO_FATAL_FAILURE(ExpectElementsCopiedOwningWords(
      f.ctx.FindQueue("s"), f.ctx.FindQueue("d"), {0x12345678u, 0x0BADF00Du}));
}

TEST(DynamicArrayNewSimulation, DeclNewWithoutInitGivesEachElementItsOwnWords) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int d[] = new[3];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  LowerAndRun(design, f);
  ASSERT_NO_FATAL_FAILURE(
      ExpectDefaultElementsOwnWords(f.ctx.FindQueue("d"), 3u));
}

TEST(DynamicArrayNewSimulation, DeclNewWithInitGivesDestinationItsOwnWords) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int s[] = '{32'h1234_5678, 32'h0BAD_F00D};\n"
      "  int d[] = new[2](s);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  LowerAndRun(design, f);
  ASSERT_NO_FATAL_FAILURE(ExpectElementsCopiedOwningWords(
      f.ctx.FindQueue("s"), f.ctx.FindQueue("d"), {0x12345678u, 0x0BADF00Du}));
}

TEST(DynamicArrayNewSimulation, NewCopiesAFixedArrayInitializer) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int isrc[3] = '{5, 6, 7};\n"
      "  int a[], b[], c[];\n"
      "  initial begin\n"
      "    a = new[3](isrc); b = new[2](isrc); c = new[4](isrc);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", a[0], a[2], b.size(),\n"
      "             b[1], c[2], c[3]);\n"
      "    c = new[4];\n"
      "    $display(\"%0d %0d\", c.size(), c[0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5 7 2 6 7 0\n4 0\n");
}

TEST(DynamicArrayNewSimulation, NewFillsA4StateArrayWithX) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "  logic [3:0] lda[];\n"
      "  bit [3:0] bda[];\n"
      "  function void init(); lda = new[2]; bda = new[2]; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  logic [3:0] lda[];\n"
      "  bit [3:0] bda[];\n"
      "  C c = new;\n"
      "  initial begin\n"
      "    lda = new[2]; bda = new[2]; c.init();\n"
      "    $display(\"%b %0d %0d %b %0d %0d\", lda[1], $isunknown(lda),\n"
      "             $isunknown(bda), c.lda[0], $isunknown(c.lda),\n"
      "             $isunknown(c.bda));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "xxxx 1 0 xxxx 1 0\n");
}

TEST(DynamicArrayNewSimulation, SelectWithinAnElementReadsItsBits) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [7:0] d [];\n"
      "  logic [7:0] fd [2][];\n"
      "  initial begin\n"
      "    d = new[2];\n"
      "    d[1] = 8'h9A;\n"
      "    fd[1] = new[1];\n"
      "    fd[1][0] = 8'h6C;\n"
      "    $display(\"%b %b %b %h %b %b %b\", d[1][3], d[1][2], d[5][3],\n"
      "             d[1][7:4], fd[1][0][3], fd[1][0][4], fd[1][3][3]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 0 x 9 1 0 x\n");
}

TEST(DynamicArrayNewSimulation, NewSizesADynamicSubarrayOfAFixedArray) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int arr[2][][];\n"
      "  initial begin\n"
      "    arr[0] = new[4];\n"
      "    arr[0][0] = new[2];\n"
      "    arr[0][0][1] = 77;\n"
      "    $display(\"%0d %0d %0d %0d %0d\", arr[0].size(), arr[0][0].size(),\n"
      "             arr[0][0][1], arr[0][1].size(), arr[1].size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4 2 77 0 0\n");
}

TEST(DynamicArrayNewSimulation,
     NewSizesADynamicArrayOfFixedArraysInAFixedArray) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int a[3][][5];\n"
      "  initial begin\n"
      "    a[2] = new[4];\n"
      "    a[2][1][3] = 7;\n"
      "    $display(\"%0d %0d %0d %0d\", a[2][1][3], $size(a), a[2].size(),\n"
      "             a[0].size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "7 3 4 0\n");
}

TEST(DynamicArrayNewSimulation, NewSizesAMultiDimFixedElementOfAFixedArray) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int b[2][][2][3:1];\n"
      "  initial begin\n"
      "    b[1] = new[2];\n"
      "    b[1][1][0][1] = 9;\n"
      "    b[1][1][1][3] = 4;\n"
      "    $display(\"%0d %0d %0d %0d\", b[1][1][0][1], b[1][1][1][3],\n"
      "             b[1][1][0][2], b[1].size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "9 4 0 2\n");
}

TEST(DynamicArrayNewSimulation, NewSizesEachElementOfAnArrayOfDynamicArrays) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int d[][];\n"
      "  int fx[2][];\n"
      "  initial begin\n"
      "    int l[][];\n"
      "    d = new[3]; d[1] = new[2]; d[2] = new[5]; d[1][1] = 9;\n"
      "    fx[1] = new[3]; fx[1][2] = 6;\n"
      "    l = new[2]; l[0] = new[4]; l[0][3] = 8;\n"
      "    $display(\"%0d %0d %0d %0d %0d\", d.size(), d[0].size(), "
      "d[1].size(),\n"
      "             d[2].size(), d[1][1]);\n"
      "    $display(\"%0d %0d %0d %0d %0d\", fx[0].size(), fx[1].size(), "
      "fx[1][2],\n"
      "             l[0].size(), l[0][3]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "3 0 2 5 9\n0 3 6 4 8\n");
}

TEST(DynamicArrayNewSimulation, UnsignedSizeWithTopBitSetIsNotNegative) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C; int d[]; endclass\n"
      "  bit [3:0] n = 4'd8;\n"
      "  int a[] = new[4'd8];\n"
      "  int b[];\n"
      "  C c;\n"
      "  initial begin\n"
      "    b = new[n];\n"
      "    c = new;\n"
      "    c.d = new[n];\n"
      "    $display(\"%0d %0d %0d\", a.size(), b.size(), c.d.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "8 8 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     ClauseArr1AndArr2DeclarationsSizeTheOuterArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int arr1 [][2][3] = new [4]; int arr2 [][] = new [4];\n"
                 "  initial $display(\"%0d %0d %0d %0d\", arr1.size(), "
                 "arr1[3][1][2], arr2.size(), arr2[0].size());\n"
                 "endmodule\n",
                 f),
      "4 0 4 0\n");
}

TEST(DynamicArrayNewSimulation,
     DISABLED_NewThroughAnUncreatedElementCreatesNothing) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int arr [2][][];\n"
                       "  initial begin\n"
                       "    arr[0] = new [4]; arr[0][0] = new [2];\n"
                       "    arr[1][0] = new [2];\n"
                       "    $display(\"%0d %0d %0d\", arr[1].size(), "
                       "arr[0].size(), arr[0][0].size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 4 2\n");
}

TEST(DynamicArrayNewSimulation, SizeIsEvaluatedBeforeTheInitializer) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  string log; int n = 2; int src [3] = '{4, 5, 6};\n"
                 "  function automatic int f(); log = {log, \"f\"}; return n; "
                 "endfunction\n"
                 "  typedef int a3_t [3];\n"
                 "  function automatic a3_t g();\n"
                 "    log = {log, \"g\"}; n = 3; return src;\n"
                 "  endfunction\n"
                 "  int d [];\n"
                 "  initial begin\n"
                 "    d = new[f()](g());\n"
                 "    $display(\"%s %0d\", log, d.size());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "fg 2\n");
}

TEST(DynamicArrayNewSimulation, DISABLED_DeclarationSizeFromAFunctionCall) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string log; int src [3] = '{4, 5, 6};\n"
                       "  function automatic int f(); log = {log, \"f\"}; "
                       "return 2; endfunction\n"
                       "  int d [] = new[f()](src);\n"
                       "  initial #1 $display(\"%s %0d %0d\", log, d.size(), "
                       "d[1]);\n"
                       "endmodule\n",
                       f),
            "f 2 5\n");
}

TEST(DynamicArrayNewSimulation,
     DISABLED_InitializerFromAFunctionCallOrADeclarationPattern) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int src [3] = '{4, 5, 6};\n"
                 "  typedef int a3_t [3];\n"
                 "  function automatic a3_t g(); return src; endfunction\n"
                 "  int p [] = new[2]('{7, 8, 9});\n"
                 "  int d [];\n"
                 "  initial begin\n"
                 "    d = new[2](g());\n"
                 "    $display(\"%0d %0d %0d %0d\", d[1], d.size(), p[1], "
                 "p.size());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5 2 8 2\n");
}

TEST(DynamicArrayNewSimulation,
     NewWithoutAnInitializerDiscardsEarlierElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int d []; logic [7:0] l [];\n"
                       "  initial begin\n"
                       "    d = new[3]; d[0] = 5; d[2] = 7; d = new[3];\n"
                       "    $display(\"%0d %0d\", d[0], d[2]);\n"
                       "    d[1] = 4; d = new[5];\n"
                       "    $display(\"%0d %0d %0d\", d[1], d[4], d.size());\n"
                       "    l = new[2]; l[1] = 1; l = new[4];\n"
                       "    $display(\"%b %b %b\", l[0], l[1], l[3]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0\n0 0 5\nxxxxxxxx xxxxxxxx xxxxxxxx\n");
}

TEST(DynamicArrayNewSimulation, RefToAnElementOutdatedByNewWritesNothing) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int d [];\n"
                       "  task automatic tk(ref int r); d = new[3]; r = 9; "
                       "endtask\n"
                       "  initial begin\n"
                       "    d = new[3]; d[1] = 4; tk(d[1]);\n"
                       "    $display(\"%0d %0d\", d[1], d.size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 3\n");
}

TEST(DynamicArrayNewSimulation,
     AClassPropertyDeclaredWithNewHoldsDefaultElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class E; int v = 5; endclass\n"
          "  class C;\n"
          "    int a [] = new[2];\n"
          "    logic [3:0] x [] = new[2];\n"
          "    string s [] = new[2];\n"
          "    E e [] = new[2];\n"
          "  endclass\n"
          "  C c = new;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d %0d\", c.a.size(), c.x.size(), "
          "c.s.size(),\n"
          "             c.e.size());\n"
          "    $display(\"%0d %b %0d %0d\", c.a[1], c.x[1], c.s[1] == \"\",\n"
          "             c.e[1] == null);\n"
          "    c.a[1] = 7; c.x[0] = 4'b1010; c.s[1] = \"hi\"; c.e[1] = new;\n"
          "    $display(\"%0d %0d %b %b\", c.a[0], c.a[1], c.x[0], c.x[1]);\n"
          "    $display(\"%s %0d %0d\", c.s[1], c.e[1].v, c.e[0] == null);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 2 2 2\n0 xxxx 1 1\n0 7 1010 xxxx\nhi 5 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation,
     AClassPropertyDeclaredWithNewCopiesItsInitializer) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int src [3] = '{4, 5, 6};\n"
          "  class C;\n"
          "    int b [3] = '{1, 2, 3};\n"
          "    int cut [] = new[2](b);\n"
          "    int pad [] = new[4](cut);\n"
          "    int top [] = new[3](src);\n"
          "  endclass\n"
          "  C c;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    $display(\"%0d %0d %0d\", c.cut.size(), c.cut[0], c.cut[1]);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", c.pad.size(), c.pad[0], "
          "c.pad[1],\n"
          "             c.pad[2], c.pad[3]);\n"
          "    $display(\"%0d %0d %0d %0d\", c.top.size(), c.top[0], "
          "c.top[1],\n"
          "             c.top[2]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 1 2\n4 1 2 0 0\n3 4 5 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation,
     AClassPropertyDeclaredWithNewIsSizedByItsClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class P #(int N = 2); int a [] = new[N]; endclass\n"
                       "  class D; int n = 3; int a [] = new[n + 1]; endclass\n"
                       "  P p = new;\n"
                       "  P #(5) q = new;\n"
                       "  D d = new;\n"
                       "  initial $display(\"%0d %0d %0d\", p.a.size(), "
                       "q.a.size(), d.a.size());\n"
                       "endmodule\n",
                       f),
            "2 5 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation, AClassPropertyDeclaredWithNewOfZeroIsEmpty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    int b [2] = '{1, 2};\n"
                 "    int z [] = new[0];\n"
                 "    int y [] = new[0](b);\n"
                 "  endclass\n"
                 "  C c = new;\n"
                 "  initial $display(\"%0d %0d\", c.z.size(), c.y.size());\n"
                 "endmodule\n",
                 f),
      "0 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation, AClassPropertyOfANegativeSizeIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  class C;\n"
      "    int n [] = new[-1];\n"
      "  endclass\n"
      "  C c = new;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "dynamic array new[] size is negative", 3,
                            "7.5.1"));
}

TEST(DynamicArrayNewSimulation, AStaticClassPropertyDeclaredWithNewIsSized) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    static int b [2] = '{8, 9};\n"
                       "    static int s [] = new[3];\n"
                       "    static int u [] = new[3](b);\n"
                       "  endclass\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d\", C::s.size(), C::s[2]);\n"
                       "    $display(\"%0d %0d %0d %0d\", C::u.size(), "
                       "C::u[0], C::u[1], C::u[2]);\n"
                       "    C::s[2] = 6;\n"
                       "    $display(\"%0d %0d\", C::s[1], C::s[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 0\n3 8 9 0\n0 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation, ABaseClassPropertyDeclaredWithNewIsSized) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class B; int a [] = new[2]; int k [] = new[1]; endclass\n"
                 "  class D extends B;\n"
                 "    int a [] = new[3];\n"
                 "    function int up(); return super.a.size(); endfunction\n"
                 "  endclass\n"
                 "  D d = new;\n"
                 "  initial $display(\"%0d %0d %0d\", d.a.size(), d.up(), "
                 "d.k.size());\n"
                 "endmodule\n",
                 f),
      "3 2 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation,
     NewAssignedToAClassPropertyCopiesAModulesArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int src [3] = '{4, 5, 6};\n"
                 "  int q [$] = {7, 8};\n"
                 "  class C; int a []; endclass\n"
                 "  C c = new;\n"
                 "  initial begin\n"
                 "    c.a = new[2](src);\n"
                 "    $display(\"%0d %0d %0d\", c.a.size(), c.a[0], c.a[1]);\n"
                 "    c.a = new[3](q);\n"
                 "    $display(\"%0d %0d %0d %0d\", c.a.size(), c.a[0], "
                 "c.a[1], c.a[2]);\n"
                 "    c.a = new[4](c.a);\n"
                 "    $display(\"%0d %0d %0d %0d\", c.a.size(), c.a[0], "
                 "c.a[1], c.a[3]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 4 5\n3 7 8 0\n4 7 8 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation,
     ANegativeSizeAssignedToAClassPropertyIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  class C; int a []; endclass\n"
      "  C c = new;\n"
      "  int n = -1;\n"
      "  initial c.a = new[n];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "dynamic array new[] size is negative", 5,
                            "7.5.1"));
}

TEST(DynamicArrayNewSimulation, ADeclarationsNewStartsEachElementAtItsDefault) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  logic [3:0] pl [] = new[2];\n"
          "  int pi [] = new[2];\n"
          "endpackage\n"
          "module t;\n"
          "  typedef logic [1:0] n_t;\n"
          "  logic [3:0] l [] = new[2];\n"
          "  n_t n [] = new[1];\n"
          "  logic [3:0] s [] = '{4'h5};\n"
          "  logic [3:0] g [] = new[2](s);\n"
          "  bit [1:0] b [] = new[1];\n"
          "  initial begin\n"
          "    $display(\"%b %b %b %b\", l[0], l[1], n[0], b[0]);\n"
          "    $display(\"%b %b %b %0d\", g[0], g[1], p::pl[1], p::pi[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "xxxx xxxx xx 00\n"
      "0101 xxxx xxxx 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     HandlesAndRealsOfABlockOrAPackageStartAtNullAnd0) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "package p;\n"
                "  class C; int v = 3; endclass\n"
                "  typedef real r_t;\n"
                "  C pc [] = new[2];\n"
                "  C pq [$];\n"
                "  r_t pr [] = new[1];\n"
                "endpackage\n"
                "module t;\n"
                "  import p::*;\n"
                "  class Q; C cq [$]; endclass\n"
                "  typedef logic [1:0] n_t;\n"
                "  typedef struct { logic [1:0] v; } s_t;\n"
                "  function automatic int nulls();\n"
                "    C b [];\n"
                "    b = new[2];\n"
                "    return (b[0] == null) + (b[1] == null);\n"
                "  endfunction\n"
                "  initial begin\n"
                "    C b []; r_t r []; n_t n []; s_t s []; Q q;\n"
                "    b = new[2]; r = new[1]; n = new[1]; s = new[1]; q = new;\n"
                "    $display(\"%0d %0d %0d\", b[0] == null, pc[1] == null, "
                "nulls());\n"
                "    $display(\"%f %f %b %b\", r[0], pr[0], n[0], s[0].v);\n"
                "    $display(\"%0d %0d\", q.cq[3] == null, pq[3] == null);\n"
                "  end\n"
                "endmodule\n",
                f),
            "1 1 2\n"
            "0.000000 0.000000 xx xx\n"
            "1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     AnElementArrayOrRowsResizedWithThemselvesAreKept) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  int aq [2][];\n"
                "  int aa [int][];\n"
                "  int d [][];\n"
                "  initial begin\n"
                "    aq[0] = '{7, 8}; aq[0] = new[3](aq[0]);\n"
                "    aa[5] = '{4, 6}; aa[5] = new[1](aa[5]);\n"
                "    $display(\"%0d %0d %0d\", aq[0][0], aq[0][1], aq[0][2]);\n"
                "    $display(\"%0d %0d\", aa[5].size(), aa[5][0]);\n"
                "    d = '{'{1, 2}, '{3}};\n"
                "    d[0] = new[3](d[0]);\n"
                "    d = new[3](d);\n"
                "    $display(\"%0d %0d %0d\", d[0].size(), d[1].size(), "
                "d[2].size());\n"
                "    $display(\"%0d %0d %0d\", d[0][1], d[0][2], d[1][0]);\n"
                "    d = new[1](d);\n"
                "    $display(\"%0d %0d\", d.size(), d[0][1]);\n"
                "  end\n"
                "endmodule\n",
                f),
            "7 8 0\n"
            "1 4\n"
            "3 1 0\n"
            "2 0 3\n"
            "1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     ADeclarationsNewCopiesAFixedArrayOrATypedPattern) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int a3_t [3];\n"
          "  int src [3] = '{4, 5, 6};\n"
          "  int p [] = new[2](a3_t'{7, 8, 9});\n"
          "  int c [] = new[4](src);\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d\", p.size(), p[0], p[1]);\n"
          "    $display(\"%0d %0d %0d %0d\", c.size(), c[0], c[2], c[3]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 7 8\n"
      "4 4 6 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
