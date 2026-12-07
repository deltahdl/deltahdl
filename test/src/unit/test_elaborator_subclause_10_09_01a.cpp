#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ArrayLiteralElaboration, SimpleArrayOk) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int arr[1:0] = '{10, 20};\n"
             "endmodule\n"));
}

TEST(ArrayLiteralElaboration, NestedBracesOk) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct { int a; int b; } ms_t;\n"
             "  ms_t ms[1:0] = '{'{0, 0}, '{1, 1}};\n"
             "endmodule\n"));
}

TEST(ArrayLiteralElaboration, DefaultKeyOk) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic [7:0] arr [0:3];\n"
             "  initial arr = '{default: 8'd0};\n"
             "endmodule\n"));
}

TEST(ArrayLiteralElaboration, SizeMismatchError) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int arr[1:0] = '{10, 20, 30};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 3 elements, but array "
                            "dimension requires 2",
                            2, "10.9.1"));
}

TEST(ArrayLiteralElaboration, FlatInitIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef struct { int a; int b; } ms_t;\n"
      "  ms_t ms[1:0] = '{0, 0, 1, 1};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern for an array of structures "
                            "shall nest a pattern per structure",
                            3, "5.10"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "assignment pattern has 4 elements, but array "
                             "dimension requires 2",
                             3, "10.9.1"));
}

TEST(ArrayLiteralElaboration, DuplicateIndexError) {
  ElabFixture f;
  ElaborateSrc(
      "module top();\n"
      "  int arr[0:2] = '{0: 1, 1: 2, 0: 3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "duplicate index key '0' in array pattern", 2,
                            "10.9.1"));
}

TEST(ArrayLiteralElaboration, ReplicationOk) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int arr[0:2] = '{3{0}};\n"
             "endmodule\n"));
}

TEST(ArrayLiteralElaboration, IndexKeyOk) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int arr[0:2] = '{0: 10, 1: 20, 2: 30};\n"
             "endmodule\n"));
}

TEST(ArrayLiteralElaboration, PositionalArrayElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int arr [3];\n"
      "  initial arr = '{1, 2, 3};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayLiteralElaboration, NarrowToWideElementOk) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int arr[0:1] = '{1'b1, 1'b1};\n"
             "endmodule\n"));
}

TEST(ArrayLiteralElaboration, TypeKeyArrayOk) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int arr[0:2] = '{int: 42};\n"
             "endmodule\n"));
}

TEST(ArrayLiteralElaboration, KeyedPatternUncoveredElementError) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int arr[0:2] = '{0: 10, 2: 30};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "keyed array pattern does not cover all elements",
                            2, "10.9.1"));
}

TEST(ArrayLiteralElaboration, BitElementNoSizeWarning) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  bit arr[1:0] = '{1, 1};\n"
             "endmodule\n"));
}

TEST(ArrayLiteralElaboration, ArrayItemInPatternInAForkArmNames10_9_1) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int AI3[1:3];\n"
      "  AI3 A3;\n"
      "  int A2[1:2];\n"
      "  initial begin\n"
      "    fork\n"
      "      A2 = '{A3, A3};\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array-typed identifier in assignment pattern", 7,
                            "10.9.1"));
}

TEST(ArrayLiteralElaboration,
     ArrayItemInPatternInAnAssertionPassStatementNames10_9_1) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int AI3[1:3];\n"
      "  AI3 A3;\n"
      "  int A2[1:2];\n"
      "  logic ok;\n"
      "  initial assert (ok) A2 = '{A3, A3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array-typed identifier in assignment pattern", 6,
                            "10.9.1"));
}

TEST(ArrayLiteralElaboration,
     ArrayItemInPatternInAnAssertionFailStatementNames10_9_1) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int AI3[1:3];\n"
      "  AI3 A3;\n"
      "  int A2[1:2];\n"
      "  logic ok;\n"
      "  initial assert (ok) else A2 = '{A3, A3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array-typed identifier in assignment pattern", 6,
                            "10.9.1"));
}

TEST(ArrayLiteralElaboration, ArrayItemInPatternInARandcaseItemNames10_9_1) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int AI3[1:3];\n"
      "  AI3 A3;\n"
      "  int A2[1:2];\n"
      "  initial randcase 1: A2 = '{A3, A3}; endcase\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array-typed identifier in assignment pattern", 5,
                            "10.9.1"));
}

TEST(ArrayLiteralElaboration,
     ArrayItemInPatternInARandsequenceCodeBlockNames10_9_1) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int AI3[1:3];\n"
      "  AI3 A3;\n"
      "  int A2[1:2];\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { A2 = '{A3, A3}; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array-typed identifier in assignment pattern", 7,
                            "10.9.1"));
}

TEST(ArrayLiteralElaboration,
     ArrayItemInPatternInAForLoopInitializationNames10_9_1) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int AI3[1:3];\n"
      "  AI3 A3;\n"
      "  int A2[1:2];\n"
      "  int i;\n"
      "  initial for (A2 = '{A3, A3}; i < 1; i = i + 1) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array-typed identifier in assignment pattern", 6,
                            "10.9.1"));
}

TEST(ArrayLiteralElaboration, ArrayItemInPatternInAForLoopStepNames10_9_1) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int AI3[1:3];\n"
      "  AI3 A3;\n"
      "  int A2[1:2];\n"
      "  int i;\n"
      "  initial for (i = 0; i < 1; A2 = '{A3, A3}) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array-typed identifier in assignment pattern", 6,
                            "10.9.1"));
}

TEST(ArrayLiteralElaboration, TypeKeyThatCannotMatchDoesNotCoverTheArray) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  logic [7:0] arr[0:2] = '{int: 8'h05};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "keyed array pattern does not cover all elements",
                            2, "10.9.1"));
}

TEST(ArrayLiteralElaboration, TypeKeyMatchingTheElementTypeCoversTheArray) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic arr[0:2] = '{logic: 1'b1};\n"
             "  bit signed [7:0] brr[0:1] = '{byte: 8'h05};\n"
             "endmodule\n"));
}

TEST(ArrayLiteralElaboration, TypeKeyCoversEveryDimensionOfAMultidimArray) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int d[0:1][0:1] = '{int: 5};\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, TypedefTypeKeyCoversElements) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "typedef logic [7:0] byte_t;\n"
      "module m;\n"
      "  byte_t arr[3] = '{byte_t: 8'h1};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayPatternElaboration, TypeKeyMatchesByFullType) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int myint;\n"
      "module m;\n"
      "  myint arr[3] = '{int: 5};\n"
      "  logic [7:0] b[2] = '{logic: 1'b1};\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "keyed array pattern does not cover all elements",
                             3, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "keyed array pattern does not cover all elements",
                            4, "10.9.1"));
}

TEST(ArrayPatternElaboration, NestedPatternCountedAgainstItsDimension) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int a[2][3] = '{'{1, 2}, '{3, 4, 5}};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 3",
                            2, "10.9.1"));
}

TEST(ArrayPatternElaboration, TypeKeyCoversStructureElementsByMembers) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { int x, y; } s_t;\n"
      "typedef struct { int x; byte y; } t_t;\n"
      "module m;\n"
      "  s_t arr[2] = '{int: 7};\n"
      "  t_t brr[2] = '{int: 7};\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "keyed array pattern does not cover all elements",
                             4, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "keyed array pattern does not cover all elements",
                            5, "10.9.1"));
}

TEST(ArrayPatternElaboration, PackedVariableInitCountedAgainstPackedDimension) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [3:0] v = '{1'b1, 1'b0};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 4",
                            2, "10.9.1"));
}

TEST(ArrayPatternElaboration, PackedPatternsMatchingTheirDimensionsElaborate) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  logic [3:0] v = '{1'b1, 1'b0, 1'b1, 1'b1};\n"
             "  logic [1:0][3:0] w = '{'{1'b1, 1'b0, 1'b1, 1'b1}, 4'h2};\n"
             "  logic [7:0] r = '{8{1'b1}};\n"
             "  logic [3:0] d = '{default: 1'b0};\n"
             "  logic [3:0] k = '{logic: 1'b1};\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, NestedPatternCountedAgainstInnerPackedDimension) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [1:0][3:0] w = '{'{1'b1, 1'b0}, 4'h2};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 4",
                            2, "10.9.1"));
}

TEST(ArrayPatternElaboration, ElementPatternCountedAgainstPackedDimension) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [3:0] a [2] = '{'{1'b1, 1'b0, 1'b1}, 4'h0};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 3 elements, but array "
                            "dimension requires 4",
                            2, "10.9.1"));
}

TEST(ArrayPatternElaboration, ProceduralPatternCountedAgainstPackedDimension) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [1:0][3:0] w;\n"
      "  initial w = '{4'h1, 4'h2, 4'h3};\n"
      "  initial begin\n"
      "    static logic [3:0] b = '{1'b1};\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 3 elements, but array "
                            "dimension requires 2",
                            3, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 1 elements, but array "
                            "dimension requires 4",
                            5, "10.9.1"));
}

TEST(ArrayPatternElaboration, TypedefPackedDimensionsCounted) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef logic [3:0] nib_t;\n"
      "  nib_t [1:0] w = '{'{1'b1, 1'b0}, 4'h0};\n"
      "  nib_t v = '{1'b1};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 4",
                            3, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 1 elements, but array "
                            "dimension requires 4",
                            4, "10.9.1"));
}

TEST(ArrayPatternElaboration, TypedefUnpackedDimensionsComeBeforePackedOnes) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  typedef logic [3:0] row_t [2];\n"
             "  row_t a [3] = '{'{4'h1, 4'h2}, '{4'h3, 4'h4}, '{4'h5, 4'h6}};\n"
             "  initial begin\n"
             "    static row_t r = '{4'h1, 4'h2};\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, PackageScopedTypePackedDimensionCounted) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  typedef logic [3:0] nib_t;\n"
      "endpackage\n"
      "module m;\n"
      "  initial begin\n"
      "    static p::nib_t [1:0] w = '{4'h1, 4'h2, 4'h3};\n"
      "  end\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 3 elements, but array "
                            "dimension requires 2",
                            6, "10.9.1"));
}

TEST(ArrayPatternElaboration, KeyedPackedPatternUncoveredElementError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [3:0] v = '{0: 1'b1, 1: 1'b0};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "keyed array pattern does not cover all elements",
                            2, "10.9.1"));
}

TEST(ArrayPatternElaboration, PortConnectionCountedAgainstPackedDimension) {
  ElabFixture f;
  ElaborateSrc(
      "module sc(input logic [15:0] p);\n"
      "endmodule\n"
      "module sa(input logic [3:0] p [2]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic x, y;\n"
      "  logic [3:0] rows [2];\n"
      "  sc u1(.p('{x, y}));\n"
      "  sc u2(.p('{16{x}}));\n"
      "  sa u3(.p(rows));\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 16",
                            8, "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ArrayPatternElaboration, ContinuousAssignmentPatternCountedAgainstTarget) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire [7:0] w [0:2];\n"
      "  assign w = '{8'h1, 8'h2};\n"
      "  logic [3:0] v;\n"
      "  assign v = '{1'b1, 1'b0};\n"
      "  int a [2][3];\n"
      "  assign a = '{'{1, 2}, '{3, 4, 5}};\n"
      "  wire [3:0] n = '{1'b1};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 3",
                            3, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 4",
                            5, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 3",
                            7, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 1 elements, but array "
                            "dimension requires 4",
                            8, "10.9.1"));
}

TEST(ArrayPatternElaboration, ContinuousAssignmentPatternMatchingTargetOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  wire [7:0] w [0:2];\n"
             "  assign w = '{8'h1, 8'h2, 8'h3};\n"
             "  logic [3:0] v;\n"
             "  assign v = '{4{1'b1}};\n"
             "  wire [3:0] n = '{1'b1, 1'b0, 1'b1, 1'b0};\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, PortOfPackedTypedefCountedAgainstItsDimension) {
  ElabFixture f;
  ElaborateSrc(
      "typedef logic [3:0] nib_t;\n"
      "module sub(input nib_t p);\n"
      "endmodule\n"
      "module top;\n"
      "  logic x, y;\n"
      "  sub u1(.p('{x, y}));\n"
      "  sub u2(.p('{x, y, x, y}));\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 4",
                            6, "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ArrayPatternElaboration, PortWithUnpackedDimensionsCountedAgainstThem) {
  ElabFixture f;
  ElaborateSrc(
      "module sub(input var int p [0:1]);\n"
      "endmodule\n"
      "module sa(input logic [3:0] q [2]);\n"
      "endmodule\n"
      "module top;\n"
      "  sub u(.p('{5, 6, 7}));\n"
      "  sa v(.q('{'{1'b1, 1'b0}, 4'h0}));\n"
      "  sd w(.d('{1, 2, 3}));\n"
      "endmodule\n"
      "module sd(input var int d []);\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 3 elements, but array "
                            "dimension requires 2",
                            6, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 4",
                            7, "10.9.1"));
}

TEST(ArrayLiteralElaboration,
     AKeyedItemThatLeavesAnElementOfItsSubarrayUncoveredIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef int pair_t [2];\n"
      "  int f [int][2] = '{3: '{1: 9}};\n"
      "  int g [int][2] = '{3: '{1: 9, default: 2}};\n"
      "  int m [2][2] = '{0: '{1: 5}, default: pair_t'{0, 0}};\n"
      "  int n [2][2] = '{0: '{1: 5, 0: 4}, default: pair_t'{0, 0}};\n"
      "  int q [$][2] = '{'{0: 1}};\n"
      "  int r [$][2] = '{'{0: 1, 1: 2}};\n"
      "  int k [int][2] = '{default: pair_t'{1: 7}};\n"
      "  int w [int][2][2] = '{1: '{0: '{1: 3}, default: 6}};\n"
      "  int x [int][2][2] = '{1: '{0: '{1: 3, 0: 2}, default: 6}};\n"
      "endmodule\n",
      f);
  for (int line : {3, 5, 7, 9, 10}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "keyed array pattern does not cover all elements",
                              line, "10.9.1"))
        << line;
  }
  for (int line : {4, 6, 8, 11}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                               "keyed array pattern does not cover all "
                               "elements",
                               line, "10.9.1"))
        << line;
  }
}

TEST(ArrayLiteralElaboration,
     APackageOrUnitVariablesPatternIsCheckedLikeAModules) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int p_t [2];\n"
      "int uk;\n"
      "int ua [2] = '{1, 2, 3};\n"
      "int ub [2] = '{1, 2};\n"
      "p_t uc = '{1, 2, 3};\n"
      "p_t ud = '{1, 2};\n"
      "int uv [2] = '{uk: 1, default: 0};\n"
      "int uw [2] = '{1: 1, default: 0};\n"
      "package pk;\n"
      "  typedef int q_t [2];\n"
      "  int k;\n"
      "  int pa [0:2] = '{0: 10, 2: 30};\n"
      "  int pb [0:2] = '{0: 10, 2: 30, 1: 20};\n"
      "  int pf [int][2] = '{3: '{1: 9}};\n"
      "  int pg [int][2] = '{3: '{1: 9, 0: 8}};\n"
      "  int pm [2][2] = '{'{1}, '{2, 3}};\n"
      "  int pn [2][2] = '{'{1, 4}, '{2, 3}};\n"
      "  int pd [2] = '{0: 1, 0: 2};\n"
      "  int pe [2] = '{0: 1, 1: 2};\n"
      "  int pv [2] = '{k: 1, default: 0};\n"
      "  int pw [2] = '{1: 1, default: 0};\n"
      "  q_t pq = '{1};\n"
      "  q_t pr = '{1, 2};\n"
      "endpackage\n"
      "module t;\n"
      "  int ma [2] = '{1, 2, 3};\n"
      "  int mb [2] = '{1, 2};\n"
      "  pk::q_t mq = '{1};\n"
      "  pk::q_t mr = '{1, 2};\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 3 elements, but array "
                 "dimension requires 2",
                 {3, 5, 26}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 1 elements, but array "
                 "dimension requires 2",
                 {16, 22, 28}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "keyed array pattern does not cover all elements", {12, 14},
                 "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "duplicate index key '0' in array pattern", {18}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "an array pattern's index key is a constant "
                 "expression, which names no variable",
                 {7, 20}, "A.6.7.1");
  ExpectNoErrorOn(f.diag.Diagnostics(),
                  {4, 6, 8, 13, 15, 17, 19, 21, 23, 27, 29});
}

TEST(ArrayLiteralElaboration, AClassPropertysPatternIsCheckedLikeAModules) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  typedef int c_t [2];\n"
      "  int k;\n"
      "  int ca [2] = '{1, 2, 3};\n"
      "  int cb [2] = '{1, 2};\n"
      "  int cv [2] = '{k: 1, default: 0};\n"
      "  int cw [2] = '{1: 1, default: 0};\n"
      "  c_t cp = '{1};\n"
      "  c_t cq = '{1, 2};\n"
      "  class N;\n"
      "    int na [0:2] = '{0: 10, 2: 30};\n"
      "    int nb [0:2] = '{0: 10, 2: 30, 1: 20};\n"
      "  endclass\n"
      "endclass\n"
      "package pk;\n"
      "  class D;\n"
      "    int da [2][2] = '{'{1}, '{2, 3}};\n"
      "    int db [2][2] = '{'{1, 4}, '{2, 3}};\n"
      "  endclass\n"
      "endpackage\n"
      "module t;\n"
      "  class E;\n"
      "    int ea [2] = '{0: 1, 0: 2};\n"
      "    int eb [2] = '{0: 1, 1: 2};\n"
      "    static int es [int][2] = '{3: '{1: 9}};\n"
      "    static int et [int][2] = '{3: '{1: 9, 0: 8}};\n"
      "  endclass\n"
      "  int ma [2] = '{1, 2, 3};\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 3 elements, but array "
                 "dimension requires 2",
                 {4, 28}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 1 elements, but array "
                 "dimension requires 2",
                 {8, 17}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "keyed array pattern does not cover all elements", {11, 25},
                 "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "duplicate index key '0' in array pattern", {23}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "an array pattern's index key is a constant "
                 "expression, which names no variable",
                 {6}, "A.6.7.1");
  ExpectNoErrorOn(f.diag.Diagnostics(), {5, 7, 9, 12, 18, 24, 26});
}

TEST(ArrayLiteralElaboration, EachArrayTypedefOfAPackageShapesItsVariables) {
  ElabFixture f;
  ElaborateSrc(
      "package pk;\n"
      "  typedef int a_t [2];\n"
      "  typedef struct { int x; int y; } s_t;\n"
      "  typedef int b_t [3];\n"
      "  a_t va = '{1, 2, 3};\n"
      "  b_t vb = '{1, 2};\n"
      "  a_t wa = '{1, 2};\n"
      "  b_t wb = '{1, 2, 3};\n"
      "endpackage\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 3 elements, but array dimension "
                 "requires 2",
                 {5}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 2 elements, but array dimension "
                 "requires 3",
                 {6}, "10.9.1");
  ExpectNoErrorOn(f.diag.Diagnostics(), {7, 8});
}

TEST(ArrayLiteralElaboration, AnArrayItemByDefaultOrTypeKeyIsNotTakenAsAnItem) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q1 [$] = '{7};\n"
      "  int r1 [1] = '{8};\n"
      "  int a [3] = '{default: q1};\n"
      "  int b [3] = '{int: r1};\n"
      "  int c [3] = '{0: r1, default: 0};\n"
      "  initial a = '{1: 5, default: r1};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array-typed identifier in assignment pattern "
                            "targeting unpacked array",
                            6, "10.9.1"));
  ExpectNoErrorOn(f.diag.Diagnostics(), {4, 5, 7});
}

}  // namespace
