#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(UnpackedArrayValidation, UnpackedDimElaboratesRange) {
  ElabFixture f;
  auto* design = Elaborate("module m; logic x [3:0]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].name, "x");
  EXPECT_EQ(mod->variables[0].unpacked_size, 4u);
  EXPECT_EQ(mod->variables[0].unpacked_lo, 0u);
  EXPECT_TRUE(mod->variables[0].is_descending);
}

TEST(UnpackedArrayValidation, AscendingUnpackedRange) {
  ElabFixture f;
  auto* design = Elaborate("module m; logic x [0:7]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_size, 8u);
  EXPECT_FALSE(mod->variables[0].is_descending);
}

TEST(UnpackedArrayValidation, LeftBoundXzRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  logic x [1'bx:0];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked dimension range shall not contain x or z",
                            2, "7.4.2"));
}

TEST(UnpackedArrayValidation,
     XzBoundBeginningWithAClassParameterBehindASpecializationRejected) {
  ElabFixture f;
  ElaborateSrc(
      "class D #(logic [3:0] DL = 4'b0x00);\n"
      "endclass\n"
      "class K #(logic [3:0] KL = 4'd2);\n"
      "endclass\n"
      "module top;\n"
      "  logic u [D#()::DL:0];\n"
      "  logic k [K#()::KL:0];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked dimension range shall not contain x or z",
                            6, "7.4.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayValidation, BoundThroughASpecializationIsJudgedByItsValues) {
  ElabFixture f;
  ElaborateSrc(
      "parameter Q = 1;\n"
      "class D #(logic [3:0] DL = 4'b0x00);\n"
      "endclass\n"
      "class E #(parameter A = 4'b10x1, parameter B = A, parameter P = Q,\n"
      "          parameter Q = 4'bz);\n"
      "  localparam C = B;\n"
      "endclass\n"
      "class F #(parameter N = 3);\n"
      "endclass\n"
      "class T #(int N = 3);\n"
      "endclass\n"
      "module top;\n"
      "  localparam logic [3:0] MX = 4'b0x01;\n"
      "  logic k [D#(.DL(4'd3))::DL:0];\n"
      "  logic s [D#(4'd2)::DL];\n"
      "  logic w [0:D#(4'b1z00)::DL];\n"
      "  logic v [0:D#(MX)::DL];\n"
      "  logic q [0:E#(4'd1)::B];\n"
      "  logic r [0:E#(.B(4'd2))::C];\n"
      "  logic t [0:E#()::C];\n"
      "  logic m [0:E#(.B(4'd2))::A];\n"
      "  logic p [0:E#()::P];\n"
      "  logic n [0:F#(4'bx)::N];\n"
      "  logic i [0:T#(4'bx)::N];\n"
      "  logic [D#(4'd2)::DL:0] pk;\n"
      "  logic [D#(4'b1z00)::DL:0] pw;\n"
      "endmodule\n",
      f);
  for (const uint32_t kLine : {16u, 17u, 20u, 21u, 23u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "unpacked dimension range shall not contain x or z", kLine, "7.4.2"))
        << kLine;
  }
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "packed dimension range shall not contain x or z",
                            26, "7.4.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 6u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayValidation,
     ANameInASpecializationsDefaultIsJudgedWhereItsDefaultStands) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  localparam logic [3:0] PX = 4'b00x1;\n"
      "endpackage\n"
      "parameter Q = 4'b10x1;\n"
      "parameter R1 = 1;\n"
      "localparam logic [3:0] T = 4'bx;\n"
      "class D #(logic [3:0] DL = 4'd0);\n"
      "endclass\n"
      "class C #(type T = int, parameter logic [7:0] W = $bits(T),\n"
      "          parameter N = 0);\n"
      "endclass\n"
      "class E #(parameter P = Q, parameter R = 0);\n"
      "endclass\n"
      "class G #(parameter P = R1, parameter R = 0);\n"
      "endclass\n"
      "class H #(parameter P = Q, parameter Q = 2);\n"
      "  localparam L = 0;\n"
      "endclass\n"
      "class I #(parameter A = 1);\n"
      "  localparam B = 4'b1x00;\n"
      "  localparam IC = B;\n"
      "  localparam ID = 3;\n"
      "endclass\n"
      "class J #(parameter P = p::PX, parameter R = 0);\n"
      "endclass\n"
      "class K #(parameter P = D#(4'bx)::DL, parameter R = 0);\n"
      "endclass\n"
      "class L #(parameter P = D#(4'd2)::DL, parameter R = 0);\n"
      "endclass\n"
      "class M #(parameter R = 0);\n"
      "  typedef enum logic [3:0] {EA = 4'b0x01, EB = 4'b0010} e_t;\n"
      "  localparam logic [3:0] V = EA;\n"
      "  localparam logic [3:0] U = EB;\n"
      "endclass\n"
      "class O;\n"
      "  localparam logic [3:0] V = D#(4'bx)::DL;\n"
      "  localparam logic [3:0] U = D#(4'd1)::DL;\n"
      "endclass\n"
      "class S;\n"
      "  class NC #(logic [3:0] P = 4'd1);\n"
      "  endclass\n"
      "endclass\n"
      "module top;\n"
      "  logic u1 [0:C#(.N(1))::W];\n"
      "  logic u2 [0:E#(.R(1))::P];\n"
      "  logic u3 [0:G#(.R(1))::P];\n"
      "  logic u4 [0:H#(.Q(3))::P];\n"
      "  logic u5 [0:I#(2)::IC];\n"
      "  logic u6 [0:I#(2)::ID];\n"
      "  logic u7 [0:J#(.R(1))::P];\n"
      "  logic u8 [0:K#(.R(1))::P];\n"
      "  logic u9 [0:K#()::P];\n"
      "  logic u10 [0:L#(.R(1))::P];\n"
      "  logic u11 [0:M#(1)::V];\n"
      "  logic u12 [0:M#(1)::U];\n"
      "  logic u13 [0:O::V];\n"
      "  logic u14 [0:O::U];\n"
      "  logic u15 [0:S::NC#(4'bx)::P];\n"
      "  logic u16 [0:S::NC#(4'd2)::P];\n"
      "endmodule\n",
      f);
  for (const uint32_t kLine : {45u, 47u, 48u, 50u, 51u, 52u, 54u, 56u, 58u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "unpacked dimension range shall not contain x or z", kLine, "7.4.2"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 9u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayValidation,
     AParameterWithoutADefaultIsJudgedByTheTypeItIsDeclared) {
  ElabFixture f;
  ElaborateSrc(
      "typedef bit [3:0] two_t;\n"
      "typedef logic [3:0] four_t;\n"
      "class C #(parameter logic [3:0] P);\n"
      "endclass\n"
      "class T #(int N);\n"
      "endclass\n"
      "class U #(two_t N);\n"
      "endclass\n"
      "class V #(four_t N);\n"
      "endclass\n"
      "module top;\n"
      "  logic u1 [0:C#(4'b10x1)::P];\n"
      "  logic u2 [0:C#(4'b1001)::P];\n"
      "  logic u3 [0:T#(4'bx)::N];\n"
      "  logic u4 [0:U#(4'bx)::N];\n"
      "  logic u5 [0:V#(4'bx)::N];\n"
      "endmodule\n",
      f);
  for (const uint32_t kLine : {12u, 16u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "unpacked dimension range shall not contain x or z", kLine, "7.4.2"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayValidation, RightBoundXzRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  logic x [7:1'bz];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked dimension range shall not contain x or z",
                            2, "7.4.2"));
}

TEST(UnpackedArrayValidation, SizeFormXzRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  logic x [1'bx];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked dimension range shall not contain x or z",
                            2, "7.4.2"));
}

TEST(UnpackedArrayValidation, RangeAndSizeFormEquivalent) {
  ElabFixture f1;
  auto* d1 = Elaborate("module m; int x [0:7]; endmodule\n", f1);
  ASSERT_NE(d1, nullptr);

  ElabFixture f2;
  auto* d2 = Elaborate("module m; int x [8]; endmodule\n", f2);
  ASSERT_NE(d2, nullptr);

  const auto& a = d1->top_modules[0]->variables[0];
  const auto& b = d2->top_modules[0]->variables[0];
  EXPECT_EQ(a.unpacked_size, b.unpacked_size);
  EXPECT_EQ(a.unpacked_lo, b.unpacked_lo);
  EXPECT_EQ(a.is_descending, b.is_descending);
}

TEST(UnpackedArrayValidation, SizeFormDefaultsToAscendingFromZero) {
  ElabFixture f;
  auto* design = Elaborate("module m; int x [5]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_size, 5u);
  EXPECT_EQ(mod->variables[0].unpacked_lo, 0u);
  EXPECT_FALSE(mod->variables[0].is_descending);
}

TEST(UnpackedArrayValidation, NegativeBoundYieldsCorrectSize) {
  ElabFixture f;
  auto* design = Elaborate("module m; int x [-3:5]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_size, 9u);
}

TEST(UnpackedArrayValidation, ZeroBoundYieldsCorrectSize) {
  ElabFixture f;
  auto* design = Elaborate("module m; int x [0:0]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_size, 1u);
}

TEST(UnpackedArrayValidation, ZeroSizeFormRejected) {
  ElabFixture f;
  ElaborateSrc("module top; int x [0]; endmodule\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unpacked dimension size shall be a positive integer", 1, "7.4.2"));
}

TEST(UnpackedArrayValidation, NegativeSizeFormRejected) {
  ElabFixture f;
  ElaborateSrc("module top; int x [-3]; endmodule\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unpacked dimension size shall be a positive integer", 1, "7.4.2"));
}

TEST(UnpackedArrayValidation, LargeArraySupportsAtLeastTwoPowTwentyFour) {
  ElabFixture f;
  auto* design = Elaborate("module m; logic x [16777216]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_size, 16777216u);
}

TEST(UnpackedArrayValidation, TwoDimUnpackedElaborates) {
  ElabFixture f;
  auto* design = Elaborate("module m; int x [3][4]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_GT(mod->variables[0].unpacked_size, 0u);
}

TEST(UnpackedArrayValidation, ParameterSizedUnpackedDimResolves) {
  ElabFixture f;
  auto* design =
      Elaborate("module m; parameter int N = 8; logic x [N]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].name, "x");
  EXPECT_EQ(mod->variables[0].unpacked_size, 8u);
}

TEST(UnpackedArrayValidation, ParameterRangeUnpackedDimResolves) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m; parameter int N = 8; logic x [N-1:0]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_size, 8u);
  EXPECT_EQ(mod->variables[0].unpacked_lo, 0u);
  EXPECT_TRUE(mod->variables[0].is_descending);
}

TEST(UnpackedArrayValidation, LocalparamSizedUnpackedDimResolves) {
  ElabFixture f;
  auto* design =
      Elaborate("module m; localparam M = 4; int x [M]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_size, 4u);
}

TEST(UnpackedArrayValidation, LocalparamRangeUnpackedDimResolves) {
  ElabFixture f;
  auto* design =
      Elaborate("module m; localparam M = 8; logic x [M-1:0]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_size, 8u);
  EXPECT_EQ(mod->variables[0].unpacked_lo, 0u);
  EXPECT_TRUE(mod->variables[0].is_descending);
}

TEST(UnpackedArrayValidation, PackedArrayElementArrayElaborates) {
  ElabFixture f;
  auto* design =
      Elaborate("module m; logic [3:0][7:0] mem [2]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_size, 2u);
  EXPECT_EQ(mod->variables[0].width, 32u);
}

TEST(UnpackedArrayValidation, ParameterMultiDimUnpackedResolves) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m; parameter int N = 3; parameter int P = 5; int x [N][P]; "
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  ASSERT_EQ(mod->variables[0].unpacked_dim_sizes.size(), 2u);
  EXPECT_EQ(mod->variables[0].unpacked_dim_sizes[0], 3u);
  EXPECT_EQ(mod->variables[0].unpacked_dim_sizes[1], 5u);
}

TEST(UnpackedArrayValidation, ZeroValuedParameterSizeFormRejected) {
  ElabFixture f;
  ElaborateSrc("module top; parameter int Z = 0; int x [Z]; endmodule\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unpacked dimension size shall be a positive integer", 1, "7.4.2"));
}

TEST(UnpackedArrayValidation, EachDimensionKeepsBothDeclaredBounds) {
  ElabFixture f;
  auto* design =
      Elaborate("module m; logic [7:0] x [1:2][3:1]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  ASSERT_EQ(mod->variables[0].unpacked_dims.size(), 2u);
  EXPECT_EQ(std::make_pair(mod->variables[0].unpacked_dims[1].left,
                           mod->variables[0].unpacked_dims[1].right),
            std::make_pair(int64_t{3}, int64_t{1}));
}

TEST(UnpackedArrayValidation, OppositeSecondDimensionRecordsDifferently) {
  ElabFixture f1;
  auto* d1 = Elaborate("module m; logic [7:0] x [1:2][3:1]; endmodule\n", f1);
  ASSERT_NE(d1, nullptr);

  ElabFixture f2;
  auto* d2 = Elaborate("module m; logic [7:0] x [1:2][1:3]; endmodule\n", f2);
  ASSERT_NE(d2, nullptr);

  const auto& a = d1->top_modules[0]->variables[0];
  const auto& b = d2->top_modules[0]->variables[0];
  ASSERT_EQ(a.unpacked_dims.size(), 2u);
  ASSERT_EQ(b.unpacked_dims.size(), 2u);
  EXPECT_NE(std::make_pair(a.unpacked_dims[1].left, a.unpacked_dims[1].right),
            std::make_pair(b.unpacked_dims[1].left, b.unpacked_dims[1].right));
}

TEST(UnpackedArrayValidation, DeclaredDimensionCountIsRecorded) {
  ElabFixture f;
  auto* design =
      Elaborate("module m; logic [7:0] x [1:4][2:5]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].num_unpacked_dims, 2u);
}

TEST(UnpackedArrayValidation,
     DynamicSecondDimensionIsNotRecordedAsOneDimension) {
  ElabFixture f;
  auto* design = Elaborate("module m; logic [7:0] x [1:4][]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_EQ(mod->variables[0].num_unpacked_dims, 2u);
}

TEST(UnpackedArrayValidation, NegativeLowBoundIsRecordedAsDeclared) {
  ElabFixture f;
  auto* design = Elaborate("module m; int x [-3:5]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  ASSERT_EQ(mod->variables[0].unpacked_dims.size(), 1u);
  EXPECT_EQ(mod->variables[0].unpacked_dims[0].left, -3);
}

TEST(UnpackedArrayValidation, SingleDimensionFillsThePerDimensionRecord) {
  ElabFixture f;
  auto* design = Elaborate("module m; logic [7:0] x [1:4]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  ASSERT_EQ(mod->variables[0].unpacked_dims.size(), 1u);
  EXPECT_EQ(std::make_pair(mod->variables[0].unpacked_dims[0].left,
                           mod->variables[0].unpacked_dims[0].right),
            std::make_pair(int64_t{1}, int64_t{4}));
}

TEST(UnpackedArrayValidation, VariableReadInUnpackedDimIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int n;\n"
      "  const int k = 2;\n"
      "  wire [3:0] v;\n"
      "  int a [n];\n"
      "  logic [7:0] b [0:n];\n"
      "  wire w [n];\n"
      "  int q [$:v];\n"
      "  int g [k];\n"
      "  initial begin\n"
      "    int c [n];\n"
      "  end\n"
      "endmodule\n",
      f);
  const struct {
    const char* read;
    uint32_t line;
    const char* rule;
  } kReads[] = {{"n", 5, "7.4.2"}, {"n", 6, "7.4.2"}, {"n", 7, "7.4.2"},
                {"v", 8, "7.10"},  {"k", 9, "7.4.2"}, {"n", 11, "7.4.2"}};
  for (const auto& read : kReads) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::format("unpacked dimension reads '{}', which is no constant, so "
                    "the dimension is not a constant expression",
                    read.read),
        read.line, read.rule))
        << read.line;
  }
}

TEST(UnpackedArrayValidation, ConstantsInUnpackedDimsAreNotReported) {
  ElabFixture f;
  ElaborateSrc(
      "package p; parameter int N = 3; endpackage\n"
      "module m;\n"
      "  parameter int P = 4;\n"
      "  localparam int L = 2;\n"
      "  int n;\n"
      "  int fixed [4];\n"
      "  int s [$size(fixed)];\n"
      "  int t [p::N];\n"
      "  var int u [type(n)];\n"
      "  int d [P];\n"
      "  int e [0:L];\n"
      "  function int f(int x);\n"
      "    return x;\n"
      "  endfunction\n"
      "  int h [f(2)];\n"
      "  initial begin\n"
      "    typedef int word_t;\n"
      "    localparam int n = 2;\n"
      "    int c [n];\n"
      "    fork\n"
      "      int z [L];\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  for (const uint32_t kLine : {7U, 8U, 9U, 10U, 11U, 15U, 19U, 21U}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "unpacked dimension",
                               kLine, "7.4.2"))
        << kLine;
  }
}

constexpr std::string_view kXz =
    "unpacked dimension range shall not contain x or z";
constexpr std::string_view kSize =
    "unpacked dimension size shall be a positive integer";

TEST(UnpackedArrayValidation,
     XzBoundAndNonPositiveSizeReportedInInterfaceProgramCheckerAndGenerate) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc;\n"
      "  logic i1 [0:1'bx];\n"
      "  logic i2 [0];\n"
      "  logic i3 [4];\n"
      "  logic i4 [3:0];\n"
      "endinterface\n"
      "program pr;\n"
      "  logic r1 [1'bx:0];\n"
      "  logic r2 [-1];\n"
      "  logic r3 [4];\n"
      "endprogram\n"
      "checker ck;\n"
      "  logic k1 [2'bz1:0];\n"
      "  logic k2 [0];\n"
      "  logic k3 [4];\n"
      "endchecker\n"
      "module top;\n"
      "  ifc ii();\n"
      "  pr p();\n"
      "  ck c();\n"
      "  if (1) begin : g\n"
      "    logic g1 [1'bx:0];\n"
      "    logic g2 [0];\n"
      "    logic g3 [4];\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {2, 8, 13, 22}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kXz, line, "7.4.2"))
        << line;
  }
  for (uint32_t line : {3, 9, 14, 23}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kSize, line, "7.4.2"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 8u);
}

TEST(UnpackedArrayValidation,
     DISABLED_XzBoundAndNonPositiveSizeReportedOutsideModuleScopes) {
  ElabFixture f;
  ElaborateSrc(
      "logic cu1 [1'bx:0];\n"
      "logic cu2 [0];\n"
      "logic cu3 [4];\n"
      "package pk;\n"
      "  logic p1 [2'bz1:0];\n"
      "  logic p2 [-1];\n"
      "  logic p3 [3:0];\n"
      "endpackage\n"
      "class C;\n"
      "  logic c1 [1'bx:0];\n"
      "  static logic c2 [0];\n"
      "  logic c3 [4];\n"
      "endclass\n"
      "typedef struct {\n"
      "  logic s1 [1'bx:0];\n"
      "  logic s2 [0];\n"
      "  logic s3 [4];\n"
      "} us_t;\n"
      "module top;\n"
      "  function automatic void f(input logic fa [0]);\n"
      "    logic f1 [1'bx:0];\n"
      "    logic f2 [-2];\n"
      "    logic f3 [4];\n"
      "  endfunction\n"
      "  task automatic t;\n"
      "    logic t1 [0:1'bz];\n"
      "    logic t2 [0];\n"
      "    logic t3 [4];\n"
      "  endtask\n"
      "  initial begin\n"
      "    logic b1 [1'bx:0];\n"
      "    logic b2 [0];\n"
      "    logic b3 [4];\n"
      "  end\n"
      "  us_t s;\n"
      "  typedef logic td1 [1'bx:0];\n"
      "  typedef logic td2 [0];\n"
      "  typedef logic td3 [4];\n"
      "endmodule\n",
      f);
  for (uint32_t line : {1, 5, 10, 15, 21, 26, 31, 36}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kXz, line, "7.4.2"))
        << line;
  }
  for (uint32_t line : {2, 6, 11, 16, 20, 22, 27, 32, 37}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kSize, line, "7.4.2"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 17u);
}

TEST(UnpackedArrayValidation, SizeReadFromAPackedStructureParameterMember) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { int f; } s_t;\n"
      "  localparam s_t S = '{f: 2};\n"
      "  localparam int A [S.f] = '{5, 7};\n"
      "  localparam int R = A[1];\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(ParamValue(design, "R"), 7);
}

struct DimensionReport {
  uint32_t line;
  const char* message;
  const char* rule;
};

void ExpectReportsAlone(const char* design,
                        const std::vector<DimensionReport>& reports,
                        std::string_view top = "") {
  ElabFixture f;
  ElaborateSrc(design, f, top);
  EXPECT_EQ(f.diag.ErrorCount(), reports.size()) << design;
  for (const DimensionReport& report : reports) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), report.message, report.line,
                              report.rule))
        << report.line << "\n"
        << design;
  }
}

TEST(UnpackedDimensionConstants, AClasssTypedefReadingAVariableIsReported) {
  ExpectReportsAlone(
      R"(virtual class C #(int N = 1);
  static int v = 3;
  typedef int ok_t [N:0];
  typedef int size_t [v];
  typedef int down_t [v:0];
  typedef int up_t [0:v];
endclass
module t;
  C #(2)::ok_t w;
  C #(2)::size_t x;
  C #(2)::down_t y;
  C #(2)::up_t z;
endmodule
)",
      {{4, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {5, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {6, "unpacked dimension reads 'v', which is no constant", "7.4.2"}});
  ExpectReportsAlone(
      R"(virtual class C #(int N = 1);
  static int v = 3;
  typedef int ok_t [N + 1];
  typedef int sum_t [v + 1];
endclass
module t;
  C #(2)::ok_t w;
  C #(2)::sum_t x;
endmodule
)",
      {{4, "unpacked dimension reads 'v', which is no constant", "7.4.2"}});
}

TEST(UnpackedDimensionConstants,
     ADimensionReadingAVariableIsReportedInEveryScope) {
  ExpectReportsAlone(
      R"(package p;
  int v = 3;
  typedef int a_t [v];
endpackage
class K;
  static int v = 3;
  int q [v];
  typedef int a_t [v];
  typedef int ok_t [3];
endclass
module t;
  int v = 3;
  typedef int a_t [v];
  typedef struct {
    int m [v];
  } s_t;
  typedef int ok_t [3];
  int b [v];
  p::a_t w;
  K::a_t x;
  a_t y;
  s_t z;
  ok_t o;
  K k;
endmodule
)",
      {{3, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {7, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {8, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {13, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {15, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {18, "unpacked dimension reads 'v', which is no constant", "7.4.2"}});
  ExpectReportsAlone(
      R"(int v = 3;
int u [v];
int ok [3];
typedef int ut_t [v:0];
package p;
  parameter int W = 3;
  int w = 3;
  int ok [W];
  int q [w];
  function automatic int f(int a [w]);
    int b [0:w];
    int c [W];
    return 0;
  endfunction
endpackage
class K #(int N = 2);
  static int s = 3;
  function int g(int a [s], int d [N]);
    int b [s];
    int c [N];
    return 0;
  endfunction
endclass
module t;
  K #(3) k;
endmodule
)",
      {{2, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {4, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {9, "unpacked dimension reads 'w', which is no constant", "7.4.2"},
       {10, "unpacked dimension reads 'w', which is no constant", "7.4.2"},
       {11, "unpacked dimension reads 'w', which is no constant", "7.4.2"},
       {18, "unpacked dimension reads 's', which is no constant", "7.4.2"},
       {19, "unpacked dimension reads 's', which is no constant", "7.4.2"}});
  ExpectReportsAlone(
      R"(module m;
  int v = 3;
  if (1) begin : g
    int a [v];
    int b [2];
  end
  for (genvar i = 1; i < 3; i++) begin : h
    int c [i];
  end
endmodule
interface ifc;
  int v = 3; int a [v];
endinterface
module n;
  int v = 3; int q [$:v];
  int k [$:3];
  ifc i();
  function void f(int a [v]);
  endfunction
endmodule
)",
      {{4, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {12, "unpacked dimension reads 'v', which is no constant", "7.4.2"},
       {15, "unpacked dimension reads 'v', which is no constant", "7.10"},
       {18, "unpacked dimension reads 'v', which is no constant", "7.4.2"}});
}

TEST(UnpackedDimensionConstants, ACheckersDimensionIsJudgedByItsActual) {
  const char* const kCheckers =
      R"(checker c(int n); int a [n]; endchecker module m; int v = 3; c bad(v); endmodule
checker d(int n);
  int a [n];
endchecker
module k;
  localparam int L = 3;
  d ok(L);
endmodule
)";
  ExpectReportsAlone(
      kCheckers,
      {{1, "unpacked dimension reads 'n', which is no constant", "7.4.2"}},
      "m");
  ExpectReportsAlone(kCheckers, {}, "k");
}

TEST(UnpackedDimensionConstants,
     ADimensionCallingNoConstantFunctionIsReported) {
  ExpectReportsAlone(
      R"(module m;
  int v = 3;
  function int g();
    return $urandom % 4 + 1;
  endfunction
  function int h();
    return v;
  endfunction
  function int cf(int n);
    return n;
  endfunction
  int c [cf(3)];
  int a [$urandom:0];
  int b [$urandom];
  int d [g()];
  int e [h()];
  wire w [g()];
  wire x [$urandom];
  initial begin
    int p [h()];
    int q [$urandom];
    int r [cf(2)];
  end
endmodule
)",
      {{13,
        "unpacked dimension calls '$urandom', which is no constant system "
        "function",
        "7.4.2"},
       {14,
        "unpacked dimension calls '$urandom', which is no constant system "
        "function",
        "7.4.2"},
       {15, "unpacked dimension calls a function that is no constant function",
        "7.4.2"},
       {16, "unpacked dimension calls a function that is no constant function",
        "7.4.2"},
       {17, "unpacked dimension calls a function that is no constant function",
        "7.4.2"},
       {18,
        "unpacked dimension calls '$urandom', which is no constant system "
        "function",
        "7.4.2"},
       {20, "unpacked dimension calls a function that is no constant function",
        "7.4.2"},
       {21,
        "unpacked dimension calls '$urandom', which is no constant system "
        "function",
        "7.4.2"}});
}

TEST(UwireOfAnArrayMemberOfNoSize, TheDimensionAloneIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  int n = 2;
  typedef struct {logic a [n]; logic b;} s_t;
  uwire s_t s;
  assign s.a[0] = 1;
endmodule
)",
               f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "unpacked dimension reads 'n', which is no constant, so "
                    "the dimension is not a constant expression",
                    3, "7.4.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
