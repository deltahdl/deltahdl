#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(BitStreamCastElaboration, IntToPackedStructOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [7:0] hi; logic [7:0] lo; } pair_t;\n"
      "  pair_t p;\n"
      "  initial p = pair_t'(16'hCAFE);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(BitStreamCastElaboration, UnpackedArrayMatchingSizeOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  byte arr [4];\n"
      "  int result;\n"
      "  initial result = int'(arr);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(BitStreamCastElaboration, AssociativeArrayDestRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef byte amap_t [string];\n"
      "  byte src;\n"
      "  amap_t dst;\n"
      "  initial dst = amap_t'(src);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array type 'amap_t' is illegal as a "
                            "bit-stream cast destination",
                            5, "6.24.3"));
}

TEST(BitStreamCastElaboration, WildcardAssocDestRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef byte wmap_t [*];\n"
      "  byte src;\n"
      "  wmap_t dst;\n"
      "  initial dst = wmap_t'(src);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array type 'wmap_t' is illegal as a "
                            "bit-stream cast destination",
                            5, "6.24.3"));
}

TEST(BitStreamCastElaboration, ClassKeyedAssocDestRejected) {
  ElabFixture f;
  ElaborateSrc(
      "class Key;\n"
      "endclass\n"
      "module m;\n"
      "  typedef byte kmap_t [Key];\n"
      "  byte src;\n"
      "  kmap_t dst;\n"
      "  initial dst = kmap_t'(src);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array type 'kmap_t' is illegal as a "
                            "bit-stream cast destination",
                            7, "6.24.3"));
}

TEST(BitStreamCastElaboration, ClassDestFromNonClassRejected) {
  ElabFixture f;
  ElaborateSrc(
      "class Container;\n"
      "endclass\n"
      "module m;\n"
      "  int src;\n"
      "  Container c;\n"
      "  initial c = Container'(src);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot cast non-class value to a class type", 6,
                            "8.4"));
}

TEST(BitStreamCastElaboration, ClassWithLocalSourceRejected) {
  ElabFixture f;
  ElaborateSrc(
      "class Hidden;\n"
      "  local int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Hidden h;\n"
      "  int v;\n"
      "  initial v = int'(h);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class handle 'h' is illegal as a bit-stream cast "
                            "source: its class has local or protected members",
                            7, "6.24.3"));
}

TEST(BitStreamCastElaboration, ClassWithProtectedSourceRejected) {
  ElabFixture f;
  ElaborateSrc(
      "class Hidden;\n"
      "  protected int hidden;\n"
      "endclass\n"
      "module m;\n"
      "  Hidden h;\n"
      "  int v;\n"
      "  initial v = int'(h);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class handle 'h' is illegal as a bit-stream cast "
                            "source: its class has local or protected members",
                            7, "6.24.3"));
}

TEST(BitStreamCastElaboration, FixedSizeMismatchUnpackedRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte arr [3];\n"
      "  int result;\n"
      "  initial result = int'(arr);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            4, "6.24.3"));
}

TEST(BitStreamCastElaboration, UnpackedToStructWrongWidthRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [7:0] hi; logic [7:0] lo; } "
      "pair_t;\n"
      "  byte arr [3];\n"
      "  pair_t p;\n"
      "  initial p = pair_t'(arr);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 16 bits) with an "
                            "unpacked operand is illegal",
                            5, "6.24.3"));
}

TEST(BitStreamCastElaboration, ContAssignFixedSizeMismatchRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte arr [3];\n"
      "  int result;\n"
      "  assign result = int'(arr);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            4, "6.24.3"));
}

TEST(BitStreamCastElaboration, FixedSizeMismatchUnpackedDestRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef byte arr4_t [4];\n"
      "  arr4_t a;\n"
      "  initial a = arr4_t'(16'hABCD);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (16 bits to 32 bits) with an "
                            "unpacked destination is illegal",
                            4, "6.24.3"));
}

TEST(BitStreamCastElaboration, FixedSizeMatchUnpackedDestOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef byte arr4_t [4];\n"
      "  arr4_t a;\n"
      "  initial a = arr4_t'(32'hDEADBEEF);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(BitStreamCastElaboration,
     StreamSourceNarrowerThanUnpackedDestinationRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef byte arr2_t [2];\n"
      "  arr2_t a;\n"
      "  initial a = arr2_t'({>> {4'b1100}});\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (4 bits to 16 bits) with an "
                            "unpacked destination is illegal",
                            4, "6.24.3"));
}

TEST(BitStreamCastElaboration, StreamSourceMatchingUnpackedDestinationWidthOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef byte arr2_t [2];\n"
      "  arr2_t a;\n"
      "  initial a = arr2_t'({>> {8'hAB, 8'hCD}});\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(BitStreamCastElaboration, FixedSizeMismatchInAForkStatementRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte arr [3];\n"
      "  int result;\n"
      "  initial fork\n"
      "    result = int'(arr);\n"
      "  join\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            5, "6.24.3"));
}

TEST(BitStreamCastElaboration, FixedSizeMismatchInAForInitializerRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte arr [3];\n"
      "  int result;\n"
      "  int i;\n"
      "  initial\n"
      "    for (result = int'(arr); i < 1; i = i + 1)\n"
      "      i = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            6, "6.24.3"));
}

TEST(BitStreamCastElaboration, FixedSizeMismatchInAForStepRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte arr [3];\n"
      "  int result;\n"
      "  int i;\n"
      "  initial\n"
      "    for (i = 0; i < 1; result = int'(arr))\n"
      "      i = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            6, "6.24.3"));
}

TEST(BitStreamCastElaboration,
     FixedSizeMismatchInAnAssertionPassStatementRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte arr [3];\n"
      "  int result;\n"
      "  logic ok;\n"
      "  initial assert (ok) result = int'(arr);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            5, "6.24.3"));
}

TEST(BitStreamCastElaboration,
     FixedSizeMismatchInAnAssertionFailStatementRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte arr [3];\n"
      "  int result;\n"
      "  logic armed;\n"
      "  initial assert (armed) else result = int'(arr);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            5, "6.24.3"));
}

TEST(BitStreamCastElaboration, FixedSizeMismatchInARandcaseItemRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte arr [3];\n"
      "  int result;\n"
      "  initial randcase 1: result = int'(arr); endcase\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            4, "6.24.3"));
}

TEST(BitStreamCastElaboration,
     FixedSizeMismatchInARandsequenceCodeBlockRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte arr [3];\n"
      "  int result;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { result = int'(arr); };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            6, "6.24.3"));
}

TEST(BitStreamCastElab, UnpackedArrayMemberCountsEveryElement) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct { shortint address; logic [3:0] code;\n"
             "                   byte command [2]; } Control;\n"
             "  typedef bit Bits [36:1];\n"
             "  Control p, q; Bits b;\n"
             "  initial begin\n"
             "    b = Bits'(p);\n"
             "    q = Control'(b);\n"
             "  end\n"
             "endmodule\n"));
}

TEST(BitStreamCastElab, UnpackedArrayMemberSizeMismatchStillReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef struct { shortint address; logic [3:0] code;\n"
      "                   byte command [2]; } Control;\n"
      "  typedef bit Bits [28:1];\n"
      "  Control q; Bits b;\n"
      "  initial q = Control'(b);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (28 bits to 36 bits) with an "
                            "unpacked operand is illegal",
                            6, "6.24.3"));
}

TEST(BitStreamCastElab, UnpackedStructOperandOfAnotherSizeReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  struct { bit [7:0] a; shortint b; } a;\n"
      "  int b;\n"
      "  initial b = int'(a);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            4, "6.24.3"));
}

TEST(BitStreamCastElab, UnpackedStructOperandOfTheSameSizeAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  struct { shortint a; shortint b; } a;\n"
             "  int b;\n"
             "  initial b = int'(a);\n"
             "endmodule\n"));
}

TEST(BitStreamCastElab, UnpackedStructOperandWithAStringIsNotSizedHere) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct {int n; string s;} pair_t;\n"
             "  typedef bit [47:0] b48_t;\n"
             "  pair_t p;\n"
             "  b48_t b;\n"
             "  initial b = b48_t'(p);\n"
             "endmodule\n"));
}

TEST(BitStreamCastElaboration, AnArrayHoldingAQueueHasNoFixedSize) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int xq_t [2][$];\n"
      "  int x [2][$];\n"
      "  int a3 [3];\n"
      "  int x2 [2][$];\n"
      "  int y;\n"
      "  initial begin\n"
      "    x2 = xq_t'(x);\n"
      "    x2 = xq_t'(a3);\n"
      "    y = int'(x);\n"
      "    y = int'(a3);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (96 bits to 32 bits) with an "
                            "unpacked operand is illegal",
                            11, "6.24.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(BitStreamCastElaboration, AnIncrementOrAMembershipIsCastByItsWidth) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  typedef byte pa_t [2];\n"
             "  typedef bit da_t [1];\n"
             "  pa_t p;\n"
             "  da_t d;\n"
             "  logic [15:0] i;\n"
             "  initial begin\n"
             "    p = pa_t'(i++);\n"
             "    d = da_t'(i inside {3, 4});\n"
             "  end\n"
             "endmodule\n"));
}

constexpr std::string_view kParentOfArrayTypes =
    "module a;\n"
    "  typedef byte t [4];\n"
    "  typedef byte m_t [string];\n"
    "  t p;\n"
    "  b i ();\n"
    "  initial p = t'(16'h1234);\n"
    "endmodule\n";

void ExpectTheParentsCastReported(const std::string& child,
                                  std::uint32_t errors) {
  SCOPED_TRACE(child);
  const std::string kSrc = child + std::string(kParentOfArrayTypes);
  ElabFixture f;
  ElaborateSrc(kSrc, f, "a");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (16 bits to 32 bits) with an "
                            "unpacked destination is illegal",
                            LineHolding(kSrc, "p = t'(16'h1234)"), "6.24.3"));
  EXPECT_EQ(f.diag.ErrorCount(), errors);
}

TEST(BitStreamCastElaboration, AChildsCastIsSizedByItsOwnType) {
  for (const char* types :
       {"  typedef logic [15:0] t;\n  typedef logic [15:0] m_t;\n",
        "  typedef byte t [2];\n  typedef byte m_t [2];\n",
        "  import pk::*;\n"}) {
    ExpectTheParentsCastReported(std::format("package pk;\n"
                                             "  typedef byte t [2];\n"
                                             "  typedef byte m_t [2];\n"
                                             "endpackage\n"
                                             "module b;\n"
                                             "{}"
                                             "  t x;\n"
                                             "  m_t y;\n"
                                             "  initial begin\n"
                                             "    x = t'(16'hABCD);\n"
                                             "    y = m_t'(16'hABCD);\n"
                                             "  end\n"
                                             "endmodule\n",
                                             types),
                                 1u);
  }
}

TEST(BitStreamCastElaboration, AChildsArrayIsHeldAgainstItsOwnType) {
  const std::string kChild =
      "module b;\n"
      "  typedef logic [15:0] t;\n"
      "  byte arr [3];\n"
      "  t x;\n"
      "  initial x = t'(arr);\n"
      "endmodule\n";
  ExpectTheParentsCastReported(kChild, 2u);
  ElabFixture f;
  ElaborateSrc(kChild + std::string(kParentOfArrayTypes), f, "a");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 16 bits) with an "
                            "unpacked operand is illegal",
                            5, "6.24.3"));
}

TEST(BitStreamCastElaboration, AWildcardImportLeavesTheModulesOwnArrayType) {
  ElabFixture f;
  ElaborateSrc(
      "package pk; typedef shortint t; endpackage\n"
      "module m;\n"
      "  typedef byte t [4];\n"
      "  import pk::*;\n"
      "  t x;\n"
      "  initial x = t'(16'hABCD);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (16 bits to 32 bits) with an "
                            "unpacked destination is illegal",
                            6, "6.24.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(BitStreamCastElaboration, EachInstanceSizesItsArrayByItsOwnElementType) {
  ElabFixture f;
  ElaborateSrc(
      "module b #(type T = byte);\n"
      "  typedef T t [2];\n"
      "  t v;\n"
      "  initial v = t'(24'h414243);\n"
      "endmodule\n"
      "module a;\n"
      "  b #(.T(byte)) i1 ();\n"
      "  b #(.T(string)) i2 ();\n"
      "endmodule\n",
      f, "a");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast between fixed-size types of "
                            "different sizes (24 bits to 16 bits) with an "
                            "unpacked destination is illegal",
                            4, "6.24.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

std::string CastIn(std::string_view types, std::string_view cast) {
  return std::format(
      "{}"
      "  initial $display(\"%p\", {});\n"
      "endmodule\n",
      types, cast);
}

void ExpectCastAccepted(const std::string& src) {
  SCOPED_TRACE(src);
  EXPECT_TRUE(ElabOk(src));
}

void ExpectSizesReported(const std::string& src, std::string_view sizes) {
  SCOPED_TRACE(src);
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            std::format("bit-stream cast between fixed-size "
                                        "types of different sizes ({}",
                                        sizes),
                            LineHolding(src, "$display"), "6.24.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(BitStreamCastElaboration, TheRowsOfADestinationCountWhole) {
  for (const char* types : {"module m;\n"
                            "  typedef byte row_t [2];\n"
                            "  typedef row_t mat_t [3];\n",
                            "module m;\n"
                            "  typedef byte one_t [1];\n"
                            "  typedef one_t row_t [2];\n"
                            "  typedef row_t mat_t [3];\n",
                            "module m;\n"
                            "  typedef byte row_t [2];\n"
                            "  typedef row_t rows_t [3];\n"
                            "  typedef rows_t mat_t;\n",
                            "typedef byte row_t [2];\n"
                            "module m;\n"
                            "  typedef row_t mat_t [3];\n",
                            "package p; typedef byte row_t [2]; endpackage\n"
                            "module m;\n"
                            "  import p::row_t;\n"
                            "  typedef row_t mat_t [3];\n",
                            "package p; typedef byte row_t [2]; endpackage\n"
                            "module m;\n"
                            "  typedef p::row_t mat_t [3];\n"}) {
    ExpectCastAccepted(CastIn(types, "mat_t'(48'h414243444546)"));
    ExpectSizesReported(CastIn(types, "mat_t'(24'h414243)"),
                        "24 bits to 48 bits) with an unpacked destination");
  }
}

TEST(BitStreamCastElaboration, ATypeParameterSetToRowsTakesThemAll) {
  ExpectCastAccepted(
      "module b #(type T = byte);\n"
      "  initial $display(\"%p\", T'(48'h414243444546));\n"
      "endmodule\n"
      "module m;\n"
      "  typedef byte row_t [2];\n"
      "  typedef row_t mat_t [3];\n"
      "  b #(.T(mat_t)) i ();\n"
      "endmodule\n");
}

TEST(BitStreamCastElaboration, TheRowsOfAnOperandCountWhole) {
  for (const char* types : {"module m;\n"
                            "  byte a [3][2];\n",
                            "module m;\n"
                            "  typedef byte row_t [2];\n"
                            "  row_t a [3];\n",
                            "module m;\n"
                            "  typedef byte row_t [2];\n"
                            "  typedef row_t mat_t [3];\n"
                            "  mat_t a;\n",
                            "package p; typedef byte row_t [2]; endpackage\n"
                            "module m;\n"
                            "  p::row_t a [3];\n"}) {
    const std::string kTypes =
        std::format("{}  typedef bit [47:0] b48_t;\n", types);
    ExpectCastAccepted(CastIn(kTypes, "b48_t'(a)"));
    ExpectSizesReported(CastIn(kTypes, "int'(a)"),
                        "48 bits to 32 bits) with an unpacked operand");
  }
}

TEST(BitStreamCastElaboration, AnElementOfNoFixedSizeLeavesTheArrayUnjudged) {
  for (const char* element :
       {"  typedef byte e_t [$];\n", "  typedef byte e_t [];\n",
        "  typedef struct {byte b; string s;} e_t;\n",
        "  typedef struct {byte b; byte q [$];} e_t;\n"}) {
    const std::string kTypes = std::format(
        "module m;\n"
        "{}"
        "  typedef e_t two_t [2];\n"
        "  e_t a [2];\n",
        element);
    ExpectCastAccepted(CastIn(kTypes, "two_t'(24'h414243)"));
    ExpectCastAccepted(CastIn(kTypes, "int'(a)"));
  }
}

TEST(BitStreamCastElaboration, AStructureElementCountsEveryBitItHolds) {
  constexpr std::string_view kTypes =
      "module m;\n"
      "  typedef struct {byte b; byte c [2];} e_t;\n"
      "  typedef e_t two_t [2];\n"
      "  typedef bit [47:0] b48_t;\n"
      "  e_t a [2];\n";
  ExpectCastAccepted(CastIn(kTypes, "two_t'(48'h414243444546)"));
  ExpectCastAccepted(CastIn(kTypes, "b48_t'(a)"));
  ExpectSizesReported(CastIn(kTypes, "two_t'(16'h4142)"),
                      "16 bits to 48 bits) with an unpacked destination");
  ExpectSizesReported(CastIn(kTypes, "int'(a)"),
                      "48 bits to 32 bits) with an unpacked operand");
}

TEST(BitStreamCastElaboration, ARenamedAssociativeArrayIsNoDestination) {
  for (const char* names : {"  typedef a_t to_t;\n",
                            "  typedef a_t mid_t;\n  typedef mid_t to_t;\n"}) {
    const std::string kAssociative = CastIn(
        std::format("module m;\n  typedef byte a_t [string];\n{}", names),
        "to_t'(8'h41)");
    SCOPED_TRACE(kAssociative);
    ElabFixture f;
    ElaborateSrc(kAssociative, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "associative array type 'to_t' is illegal as a "
                              "bit-stream cast destination",
                              LineHolding(kAssociative, "$display"), "6.24.3"));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
    ExpectCastAccepted(
        CastIn(std::format("module m;\n  typedef byte a_t [$];\n{}", names),
               "to_t'(8'h41)"));
  }
}

TEST(BitStreamCastElaboration, AnArrayOfMoreThan32BitsOfSizeIsMeasured) {
  ExpectSizesReported(
      CastIn("module m;\n  typedef byte huge_t [536870912];\n",
             "huge_t'(32'h0)"),
      "32 bits to 4294967296 bits) with an unpacked destination");
}

}  // namespace
