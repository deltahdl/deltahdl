#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <initializer_list>
#include <string_view>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(UnpackedArrayConcatElaboration, EmptyConcatToVectorIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a; int q[$];\n"
      "  initial a = {};\n"
      "  initial q = {};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an empty concatenation, {}, is assigned only to "
                            "an unpacked array",
                            3, "10.10"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "an empty concatenation, {}, is assigned only to "
                             "an unpacked array",
                             4, "10.10"));
}

TEST(UnpackedArrayConcatElaboration, ScalarItemsElaborate) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int A[3];\n"
      "  initial A = {1, 2, 3};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
}

TEST(UnpackedArrayConcatElaboration, ArrayItemExpansion) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int A [0:1] = '{10, 20};\n"
      "  int B [0:1] = '{30, 40};\n"
      "  int C [0:3];\n"
      "  initial begin\n"
      "    C = {A, B};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* c0 = f.ctx.FindVariable("C[0]");
  auto* c1 = f.ctx.FindVariable("C[1]");
  auto* c2 = f.ctx.FindVariable("C[2]");
  auto* c3 = f.ctx.FindVariable("C[3]");
  ASSERT_NE(c0, nullptr);
  ASSERT_NE(c1, nullptr);
  ASSERT_NE(c2, nullptr);
  ASSERT_NE(c3, nullptr);
  EXPECT_EQ(c0->value.ToUint64(), 10u);
  EXPECT_EQ(c1->value.ToUint64(), 20u);
  EXPECT_EQ(c2->value.ToUint64(), 30u);
  EXPECT_EQ(c3->value.ToUint64(), 40u);
}

TEST(UnpackedArrayConcatElaboration, DynamicArrayDeclInitUnsizedLiterals) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  byte b[] = { 1, 2, 3, 4 };\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, QueueDeclInitUnsizedLiterals) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int q[$] = { 10, 20, 30 };\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, FixedArrayDeclInitUnsizedLiterals) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int a[3] = { 4, 5, 6 };\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, PackedVectorDeclInitUnsizedStillErrors) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x = { 1, 2 };\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 2, "11.4.12"));
}

TEST(UnpackedArrayConcatElaboration, AssociativeArrayTargetError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  initial aa = {1, 2, 3};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array concatenation cannot target an "
                            "associative array",
                            3, "10.10"));
}

TEST(UnpackedArrayConcatElaboration, QueueTargetElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  initial q = {1, 2, 3};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, DynamicArrayTargetElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int d[];\n"
      "  initial d = {1, 2, 3};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, MixedItemsForFixedSizeTarget) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int A[1:3] = '{1, 2, 3};\n"
      "  int B[1:9];\n"
      "  initial B = {A, 4, 5, A, 6};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, NestedBraceItemRejected) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int A3[1:3];\n"
      "  int A9[1:9];\n"
      "  initial A9 = {A3, {A3, A3}};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "nested concatenation in unpacked array "
                            "concatenation is not self-determined",
                            4, "10.10.3"));
}

TEST(UnpackedArrayConcatElaboration, NullItemRejectedForIntElementType) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  initial q = {1, null, 3};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "null is not a legal item in an unpacked array "
                            "concatenation for this target element type",
                            3, "10.10"));
}

TEST(UnpackedArrayConcatElaboration, NullItemAllowedForChandleElementType) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  chandle q[$];\n"
      "  initial q = {null, null};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, NullItemAllowedForClassElementType) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "endclass\n"
      "module m;\n"
      "  C q[$];\n"
      "  initial q = {null, null};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, NullItemAllowedForEventElementType) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  event q[$];\n"
      "  initial q = {null, null};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration,
     NullItemInArrayConcatInAForkArmNames10_10) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  initial begin\n"
      "    fork\n"
      "      q = {1, null, 3};\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "null is not a legal item in an unpacked array", 5,
                            "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     NullItemInArrayConcatInAnAssertionPassStatementNames10_10) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  logic ok;\n"
      "  initial assert (ok) q = {1, null, 3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "null is not a legal item in an unpacked array", 4,
                            "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     NullItemInArrayConcatInAnAssertionFailStatementNames10_10) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  logic ok;\n"
      "  initial assert (ok) else q = {1, null, 3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "null is not a legal item in an unpacked array", 4,
                            "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     NullItemInArrayConcatInARandcaseItemNames10_10) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  initial randcase 1: q = {1, null, 3}; endcase\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "null is not a legal item in an unpacked array", 3,
                            "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     NullItemInArrayConcatInARandsequenceCodeBlockNames10_10) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { q = {1, null, 3}; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "null is not a legal item in an unpacked array", 5,
                            "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     NullItemInArrayConcatInAForLoopInitializationNames10_10) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  int i;\n"
      "  initial for (q = {1, null, 3}; i < 1; i = i + 1) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "null is not a legal item in an unpacked array", 4,
                            "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     NullItemInArrayConcatInAForLoopStepNames10_10) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  int i;\n"
      "  initial for (i = 0; i < 1; q = {1, null, 3}) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "null is not a legal item in an unpacked array", 4,
                            "10.10"));
}

TEST(UnpackedArrayConcatElaboration, AssociativeArrayTargetInForkArmError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  initial fork\n"
      "    aa = {1, 2, 3};\n"
      "  join\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array concatenation cannot target an "
                            "associative array",
                            4, "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     AssociativeArrayTargetInForInitializerError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int i;\n"
      "  initial\n"
      "    for (aa = {1, 2, 3}; i < 1; i = i + 1)\n"
      "      i = 1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array concatenation cannot target an "
                            "associative array",
                            5, "10.10"));
}

TEST(UnpackedArrayConcatElaboration, AssociativeArrayTargetInForStepError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int i;\n"
      "  initial\n"
      "    for (i = 0; i < 1; aa = {1, 2, 3})\n"
      "      i = 1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array concatenation cannot target an "
                            "associative array",
                            5, "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     AssociativeArrayTargetInAssertionPassStatementError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  logic ok;\n"
      "  initial assert (ok) aa = {1, 2, 3};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array concatenation cannot target an "
                            "associative array",
                            4, "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     AssociativeArrayTargetInAssertionFailStatementError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  logic armed;\n"
      "  initial assert (armed) else aa = {1, 2, 3};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array concatenation cannot target an "
                            "associative array",
                            4, "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     AssociativeArrayTargetInRandcaseItemError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  initial randcase 1: aa = {1, 2, 3}; endcase\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array concatenation cannot target an "
                            "associative array",
                            3, "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     AssociativeArrayTargetInRandsequenceCodeBlockError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { aa = {1, 2, 3}; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array concatenation cannot target an "
                            "associative array",
                            5, "10.10"));
}

TEST(UnpackedArrayConcatElaboration, BlockLocalQueueTargetAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef int q_t[$];\n"
      "  initial begin\n"
      "    int r[$];\n"
      "    q_t u;\n"
      "    r = {1, 2};\n"
      "    u = {3, 4, 5};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration,
     FunctionLocalQueueTargetAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f();\n"
      "    int r[$];\n"
      "    r = {1, 2};\n"
      "    return r.size();\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, BlockLocalQueueHidesModuleScalar) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int s;\n"
      "  int q[$];\n"
      "  initial begin\n"
      "    begin int s[$]; s = {1, 2}; end\n"
      "    q = {1, 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration, BlockLocalScalarHidesModuleQueueError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  initial begin\n"
      "    int q;\n"
      "    q = {1, 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unsized constant is not allowed in a "
                            "concatenation",
                            5, "11.4.12"));
}

TEST(UnpackedArrayConcatElaboration, AssocDeclInitializedByConcatIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string] = {1, 2};\n"
      "  initial begin automatic int bb[int] = {3}; end\n"
      "  int d[] = {1, 2}; int q[$] = {1, 2};\n"
      "endmodule\n",
      f);
  for (uint32_t line : {2u, 3u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "unpacked array concatenation cannot target an "
                              "associative array",
                              line, "10.10"));
  }
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "unpacked array concatenation cannot target an "
                             "associative array",
                             4, "10.10"));
}

TEST(UnpackedArrayConcatElaboration, IncompatibleItemIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C; endclass\n"
      "module m;\n"
      "  C c; int q[$]; C cq[$];\n"
      "  initial q = {c};\n"
      "  int r[$] = {1, null};\n"
      "  initial cq = {c, null};\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class handle 'c' is not assignment compatible", 4,
                            "10.10"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "null is not a legal item in an unpacked array "
                            "concatenation",
                            5, "10.10"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "is not", 6, "10.10"));
}

TEST(UnpackedArrayConcatElaboration,
     DISABLED_ConcatenationOfArraysAsAnEqualityOperandIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int A3[1:3], A6[1:6]; bit e;\n"
      "  initial e = ({A3, A3} == A6);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an unpacked array concatenation has no "
                            "self-determined type",
                            3, "10.10"));
}

TEST(UnpackedArrayConcatElaboration, EqualityOfTwoArraysIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int A6[1:6]; bit e;\n"
      "  initial e = (A6 == A6);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(UnpackedArrayConcatElaboration,
     DISABLED_AssociativeTargetInEveryOtherContextIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int aa_t [int];\n"
      "module s(input var int x[int]); endmodule\n"
      "module m #(parameter int P[int] = {1, 2}); endmodule\n"
      "module t;\n"
      "  int a = 3, b = 4;\n"
      "  function aa_t f(); return {a, b}; endfunction\n"
      "  function void g(input int x[int]); endfunction\n"
      "  s u(.x({a, b}));\n"
      "  m mm();\n"
      "  initial g({a, b});\n"
      "endmodule\n",
      f);
  constexpr std::string_view kMessage =
      "unpacked array concatenation cannot target an associative array";
  for (const int kLine : {3, 6, 8, 10}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, kLine, "10.10"))
        << kLine;
  }
}

TEST(UnpackedArrayConcatElaboration,
     ScopedUnpackedArrayTargetTakesUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  typedef int a2_t [2];\n"
      "  int pa [2];\n"
      "  a2_t pt;\n"
      "  logic [7:0] pv;\n"
      "endpackage\n"
      "module v;\n"
      "  int va [2];\n"
      "endmodule\n"
      "module u;\n"
      "  int ua [2];\n"
      "  logic [7:0] uv;\n"
      "  v sub();\n"
      "endmodule\n"
      "module t;\n"
      "  class C;\n"
      "    static int sa [2];\n"
      "    int ca [2];\n"
      "    int cm [2][2];\n"
      "  endclass\n"
      "  C c;\n"
      "  u inst();\n"
      "  initial begin\n"
      "    c.ca = {1, 2};\n"
      "    C::sa = {1, 2};\n"
      "    c.cm[1] = {1, 2};\n"
      "    p::pa = {1, 2};\n"
      "    p::pt = {1, 2};\n"
      "    inst.ua = {1, 2};\n"
      "    inst.sub.va = {1, 2};\n"
      "    t.inst.ua = {1, 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration,
     PropertyOfAClassAnotherModuleAlsoDeclaresTakesUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module other;\n"
      "  class C;\n"
      "    int x;\n"
      "  endclass\n"
      "endmodule\n"
      "module t;\n"
      "  class C;\n"
      "    static int sa [2];\n"
      "    int ca [2];\n"
      "  endclass\n"
      "  C c;\n"
      "  other o();\n"
      "  initial begin\n"
      "    C::sa = {1, 2};\n"
      "    c.ca = {3, 4};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration,
     ArrayFormalTypedWhereItsSubroutineIsDeclaredTakesUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  typedef int a2_t [2];\n"
      "  function automatic int pf(a2_t a); return a[0]; endfunction\n"
      "endpackage\n"
      "module u;\n"
      "  typedef int ua_t [2];\n"
      "  function int uf(ua_t a); return a[0]; endfunction\n"
      "endmodule\n"
      "module t;\n"
      "  import p::pf;\n"
      "  typedef int b_t [2];\n"
      "  class B;\n"
      "    typedef int ba_t [2];\n"
      "  endclass\n"
      "  class C extends B;\n"
      "    typedef int ca_t [2];\n"
      "    function int m(ca_t a); return a[0]; endfunction\n"
      "    function int mb(ba_t a); return a[0]; endfunction\n"
      "    function int mp(p::a2_t a); return a[0]; endfunction\n"
      "    static function int sm(ca_t a); return a[1]; endfunction\n"
      "  endclass\n"
      "  function automatic int fb(b_t a); return a[0]; endfunction\n"
      "  function automatic int fp(p::a2_t a); return a[1]; endfunction\n"
      "  C c = new;\n"
      "  u inst();\n"
      "  int r;\n"
      "  initial begin\n"
      "    r = fb({1, 2});\n"
      "    r = fp({1, 2});\n"
      "    r = pf({1, 2});\n"
      "    r = p::pf({1, 2});\n"
      "    r = c.m({1, 2});\n"
      "    r = c.mb({1, 2});\n"
      "    r = c.mp({1, 2});\n"
      "    r = C::sm({1, 2});\n"
      "    r = inst.uf({1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration,
     IntegralFormalTypedWhereItsSubroutineIsDeclaredReportsUnsizedItems) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int s_t;\n"
      "function automatic int uf(s_t a); return a; endfunction\n"
      "package p;\n"
      "  typedef int s_t;\n"
      "  function automatic int pf(s_t a); return a; endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  typedef int s_t [2];\n"
      "  class C;\n"
      "    typedef int s_t;\n"
      "    function int m(s_t a); return a; endfunction\n"
      "  endclass\n"
      "  C c = new;\n"
      "  int r;\n"
      "  initial begin\n"
      "    r = c.m({1, 2});\n"
      "    r = uf({1, 2});\n"
      "    r = p::pf({1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  for (const int kLine : {16, 17, 18}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "unsized constant is not allowed in a concatenation", kLine, "11.4.12"))
        << kLine;
  }
}

TEST(UnpackedArrayConcatElaboration,
     ScopedPackedOrElementTargetStillReportsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  typedef int a2_t [2];\n"
      "  int pa [2];\n"
      "  a2_t pt;\n"
      "  logic [7:0] pv;\n"
      "endpackage\n"
      "module v;\n"
      "  int va [2];\n"
      "endmodule\n"
      "module u;\n"
      "  int ua [2];\n"
      "  logic [7:0] uv;\n"
      "  typedef logic [7:0] byte_t;\n"
      "  byte_t bv;\n"
      "  wire [7:0] uw;\n"
      "  v sub();\n"
      "endmodule\n"
      "module t;\n"
      "  class C;\n"
      "    static int sa [2];\n"
      "    int ca [2];\n"
      "    int cm [2][2];\n"
      "  endclass\n"
      "  C c;\n"
      "  u inst();\n"
      "  assign inst.uw = {1, 2};\n"
      "  initial begin\n"
      "    p::pv = {1, 2};\n"
      "    inst.uv = {1, 2};\n"
      "    c.cm[1][0] = {1, 2};\n"
      "    inst.bv = {1, 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  for (int line : {26, 28, 29, 30, 31}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "unsized constant is not allowed in a concatenation", line, "11.4.12"));
  }
}

TEST(UnpackedArrayConcatElaboration,
     InterfaceAndInstanceArrayTargetTakesUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "interface intf;\n"
      "  int ia [2];\n"
      "  logic [7:0] iv;\n"
      "endinterface\n"
      "module u(output int po [2]);\n"
      "  int ua [2];\n"
      "endmodule\n"
      "module w(intf ip);\n"
      "  initial ip.ia = {1, 2};\n"
      "endmodule\n"
      "module t;\n"
      "  intf i0();\n"
      "  virtual intf vif;\n"
      "  u ua_arr [2] ();\n"
      "  u inst(.po());\n"
      "  w wi(.ip(i0));\n"
      "  initial begin\n"
      "    vif = i0;\n"
      "    vif.ia = {3, 4};\n"
      "    ua_arr[1].ua = {5, 6};\n"
      "    inst.po = {7, 8};\n"
      "    i0.ia = {9, 10};\n"
      "    vif.iv = {1, 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_EQ(std::count_if(diags.begin(), diags.end(),
                          [](const Diagnostic& d) {
                            return d.severity == DiagSeverity::kError;
                          }),
            2);
  EXPECT_TRUE(
      ReportedError(diags, "unsized constant is not allowed in a concatenation",
                    23, "11.4.12"));
}

TEST(UnpackedArrayConcatElaboration,
     ASliceOfAnUnpackedDimensionAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int a [4];\n"
      "  int g [2][4];\n"
      "  initial begin\n"
      "    a[1:2] = {7, 8};\n"
      "    a[0 +: 2] <= {7, 8};\n"
      "    g[1][2:3] = {7, 8};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration,
     APartSelectOfAnElementStillRejectsUnsizedItems) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int a [4];\n"
      "  initial a[1][7:0] = {7, 8};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unsized constant is not allowed in a "
                            "concatenation",
                            3, "11.4.12"));
}

TEST(UnpackedArrayConcatElaboration,
     ASecondPartSelectAfterASliceTargetIsReported) {
  ElabFixture accepted;
  ElaborateSrc(
      "module m;\n"
      "  int a [3:0];\n"
      "  initial a[3:2] = {1, 2};\n"
      "endmodule\n",
      accepted);
  EXPECT_FALSE(accepted.has_errors);
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "module m;\n"
      "  int a [3:0];\n"
      "  initial a[3:2][1:0] = {1, 2};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a part-select ends a select; no bracket follows it", 3, "A.8.4"));
  EXPECT_TRUE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration,
     AnItemPushedOntoAQueueOfArraysAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef int row_t [2];\n"
      "  int v [2] = '{10, 20};\n"
      "  int qa [$][2];\n"
      "  int qd [$][];\n"
      "  int qq [$:4][$];\n"
      "  row_t qt [$];\n"
      "  int n;\n"
      "  function automatic void f(ref int fq [$][2]);\n"
      "    fq.push_back({5, 6});\n"
      "  endfunction\n"
      "  initial begin\n"
      "    int bq [$][2];\n"
      "    int k;\n"
      "    qa.push_back({5, v[1]});\n"
      "    qd.push_front({5, v[1]});\n"
      "    qq.insert(0, {5, v[1]});\n"
      "    qt.push_back({5, 6});\n"
      "    bq.push_back({5, 6});\n"
      "    n = qa.size();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration,
     AnItemPushedOntoAQueueOfNonArraysRejectsUnsizedItems) {
  ElabFixture f;
  ElaborateSrc(
      "int cq [$];\n"
      "module m;\n"
      "  int q [$];\n"
      "  int qa [$][int];\n"
      "  int qq [$][$];\n"
      "  int qh [$][2];\n"
      "  initial begin\n"
      "    int qh [$];\n"
      "    q.push_back({5, 6});\n"
      "    qa.push_back({5, 6});\n"
      "    qq[0].push_back({5, 6});\n"
      "    qh.push_back({5, 6});\n"
      "    cq.push_back({5, 6});\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "unsized constant is not allowed in a concatenation",
                 {9, 10, 11, 12, 13}, "11.4.12");
}

}  // namespace
