#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(StreamingUnpackElaboration, StreamingConcatAsLhsRightShiftElab) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  initial {>> {a, b}} = 16'hABCD;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingUnpackElaboration, StreamingConcatAsLhsLeftShiftElab) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  initial {<< byte {a, b}} = 16'hABCD;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingUnpackElaboration, StreamingConcatAsLhsWithSliceSizeElab) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [15:0] v;\n"
      "  initial {<< 4 {v}} = 16'hABCD;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingUnpackElaboration, StreamingConcatAsLhsFromStreamingRhsElab) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b, c, d;\n"
      "  initial {>> {a, b}} = {>> {c, d}};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingUnpackElaboration, UnpackFromBitStreamVarSourceAccepted) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  logic [15:0] s;\n"
      "  initial {>> {a, b}} = s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingUnpackElaboration, UnpackFromRealSourceRejected) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  real r;\n"
      "  initial {>> {a, b}} = r;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "source of a streaming concatenation unpack must "
                            "be a bit-stream type or another streaming "
                            "concatenation",
                            4, "11.4.14.3"));
}

TEST(StreamingUnpackElaboration, UnpackFromChandleSourceRejected) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  chandle c;\n"
      "  initial {>> {a, b}} = c;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "source of a streaming concatenation unpack must "
                            "be a bit-stream type or another streaming "
                            "concatenation",
                            4, "11.4.14.3"));
}

TEST(StreamingUnpackElaboration, UnpackFromEventSourceRejected) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  event e;\n"
      "  initial {>> {a, b}} = e;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "source of a streaming concatenation unpack must "
                            "be a bit-stream type or another streaming "
                            "concatenation",
                            4, "11.4.14.3"));
}

TEST(StreamingUnpackElaboration, EveryNonBitStreamSourceOfAnUnpackIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef real r_t;\n"
      "  logic [7:0] a, b;\n"
      "  r_t mt;\n"
      "  function void f(input real fi);\n"
      "    {>> {a, b}} = fi;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    real br;\n"
      "    {>> {a, b}} = br;\n"
      "    {>> {a, b}} = mt;\n"
      "  end\n"
      "endmodule\n",
      f);
  for (const int kLine : {6, 10, 11}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "source of a streaming concatenation unpack must "
                              "be a bit-stream type or another streaming "
                              "concatenation",
                              kLine, "11.4.14.3"))
        << kLine;
  }
}

TEST(StreamingUnpackElaboration, BitStreamSourceOfAnUnpackIsAccepted) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  wire [15:0] w;\n"
      "  real s;\n"
      "  initial begin\n"
      "    logic [15:0] s;\n"
      "    {>> {a, b}} = s;\n"
      "    {>> {a, b}} = w;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingUnpackElaboration, NonblockingAssignWithStreamingTarget) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  initial {>> {a}} <= 8'hFF;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingUnpackElaboration, NonblockingUnpackFromRealSourceRejected) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  real r;\n"
      "  initial {>> {a, b}} <= r;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "source of a streaming concatenation unpack must "
                            "be a bit-stream type or another streaming "
                            "concatenation",
                            4, "11.4.14.3"));
}

TEST(StreamingUnpackElaboration, NetInContinuousStreamingTargetRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire [3:0] w, n;\n"
      "  logic [3:0] v, u, t, x;\n"
      "  assign {>>{w}} = x;\n"
      "  assign {>>{v, {<<{n}}}} = {x, x};\n"
      "  assign {>>{u}} = x;\n"
      "  assign {<<{{t, w}}} = {x, x};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a streaming concatenation written as a target "
                            "unpacks into variables, and 'w' is a net",
                            4, "11.4.14.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a streaming concatenation written as a target "
                            "unpacks into variables, and 'n' is a net",
                            5, "11.4.14.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a streaming concatenation written as a target "
                            "holds no streaming concatenation among its "
                            "stream expressions",
                            5, "A.8.5"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "'v' is a net", 5, "11.4.14.3"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "unpacks into variables", 6,
                             "11.4.14.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a streaming concatenation written as a target "
                            "unpacks into variables, and 'w' is a net",
                            7, "11.4.14.3"));
}

TEST(StreamingUnpackElaboration, AnAssociativeArrayTargetIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef byte amap_t [string];\n"
      "  byte s [int], w [*], a, b;\n"
      "  amap_t n;\n"
      "  initial begin\n"
      "    {>>{s}} = 16'h1122;\n"
      "    {>>{a, w, b}} = 24'h112233;\n"
      "    {<<byte{n}} <= 8'h44;\n"
      "  end\n"
      "  function void f(byte p [int]);\n"
      "    byte l [byte];\n"
      "    amap_t t;\n"
      "    {>>{p}} = 8'h55;\n"
      "    {>>{l}} = 8'h66;\n"
      "    {>>{t}} = 8'h77;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  struct Target {
    const char* name;
    int line;
  };
  for (const Target& target :
       {Target{"s", 6}, Target{"w", 7}, Target{"n", 8}, Target{"p", 13},
        Target{"l", 14}, Target{"t", 15}}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "associative array '" + std::string(target.name) +
                                  "' cannot take the bits of a stream",
                              target.line, "6.24.3"))
        << target.name;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 6u);
}

TEST(StreamingUnpackElaboration, ATargetNamedLikeAnAssociativeArrayIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module m(output logic [7:0] o);\n"
      "  typedef byte fixed_t [2];\n"
      "  class C; byte v; endclass\n"
      "  byte s [int];\n"
      "  C h [int];\n"
      "  initial begin\n"
      "    byte s;\n"
      "    byte q [$];\n"
      "    fixed_t x;\n"
      "    {>>{s, o}} = 16'h1122;\n"
      "    {>>{x, q}} = 24'h112233;\n"
      "    {>>{h}} = 8'h44;\n"
      "    {>>{h[1]}} = 8'h55;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
