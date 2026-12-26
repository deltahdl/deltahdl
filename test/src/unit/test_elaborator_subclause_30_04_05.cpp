#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(FullAndParallelConnectionElaboration, VectorAndScalarEndpointsElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input sel, input [7:0] in1, in2, output [7:0] q,\n"
      "         output qs);\n"
      "  specify\n"
      "    (in1 => q) = 3;\n"
      "    (sel *> q) = 2;\n"
      "    (sel => qs) = 1;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration, FullAllowsDifferentWidthVectors) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output [3:0] b);\n"
      "  specify\n"
      "    (a *> b) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration, FullAllowsVectorToScalar) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output b);\n"
      "  specify\n"
      "    (a *> b) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration, ScalarPairAcceptsEitherOperator) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input a, output b);\n"
      "  specify\n"
      "    (a => b) = 1;\n"
      "    (a *> b) = 2;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration, ErrorParallelWidthMismatch) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input [7:0] a, output [3:0] b);\n"
      "  specify\n"
      "    (a => b) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
}

TEST(FullAndParallelConnectionElaboration, ParallelEqualWidthPartSelects) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[5:2] => b[3:0]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelPartSelectWidthMismatch) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[5:2] => b[1:0]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
}

TEST(FullAndParallelConnectionElaboration, FullAllowsPartSelectWidthMismatch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[5:2] *> b[1:0]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration, ParallelBitSelectsEqualWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[3] => b[5]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelBitSelectWidthMismatch) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[3] => b[1:0]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
}

TEST(FullAndParallelConnectionElaboration, ParallelPlusIndexedEqualWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[0+:4] => b[3:0]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelPlusIndexedWidthMismatch) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[0+:4] => b[1:0]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
}

TEST(FullAndParallelConnectionElaboration, ParallelMinusIndexedEqualWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[3-:4] => b[3:0]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

std::string ConnectionModule(const std::string& header,
                             const std::string& path) {
  return "module m" + header + ";\n  specify\n    " + path +
         "\n  endspecify\nendmodule\n";
}

void ExpectConnectionAccepted(const std::string& header,
                              const std::string& path) {
  ElabFixture f;
  auto* design = ElaborateSrc(ConnectionModule(header, path), f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

void ExpectParallelWidthReported(const std::string& header,
                                 const std::string& path) {
  ElabFixture f;
  ElaborateSrc(ConnectionModule(header, path), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
}

constexpr char kGuardedPorts[] = "(input c, input [7:0] a, output [3:0] b)";

TEST(FullAndParallelConnectionElaboration,
     ErrorStateDependentParallelWidthMismatch) {
  ExpectParallelWidthReported(kGuardedPorts, "if (c) (a => b) = 5;");
}

TEST(FullAndParallelConnectionElaboration,
     StateDependentParallelEqualWidthElaborates) {
  ExpectConnectionAccepted(kGuardedPorts, "if (c) (a[3:0] => b) = 5;");
}

TEST(FullAndParallelConnectionElaboration, ErrorIfnoneParallelWidthMismatch) {
  ExpectParallelWidthReported(kGuardedPorts, "ifnone (a => b) = 5;");
}

TEST(FullAndParallelConnectionElaboration, IfnoneParallelEqualWidthElaborates) {
  ExpectConnectionAccepted(kGuardedPorts, "ifnone (a[7:4] => b) = 5;");
}

TEST(FullAndParallelConnectionElaboration, ErrorParallelScalarToVector) {
  ExpectParallelWidthReported("(input s, output [3:0] b)", "(s => b) = 5;");
}

TEST(FullAndParallelConnectionElaboration, FullScalarToVectorElaborates) {
  ExpectConnectionAccepted("(input s, output [3:0] b)", "(s *> b) = 5;");
}

TEST(FullAndParallelConnectionElaboration, ErrorParallelVectorToScalar) {
  ExpectParallelWidthReported("(input [3:0] a, output y)", "(a => y) = 5;");
}

TEST(FullAndParallelConnectionElaboration,
     ParallelAscendingToDescendingEqualWidth) {
  ExpectConnectionAccepted("(input [0:3] a, output [7:4] b)", "(a => b) = 5;");
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelAscendingRangeWidthMismatch) {
  ExpectParallelWidthReported("(input [0:4] a, output [7:4] b)",
                              "(a => b) = 5;");
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelParameterWidthMismatch) {
  ExpectParallelWidthReported(
      " #(parameter W = 8)(input [W-1:0] a, output [3:0] b)", "(a => b) = 5;");
}

TEST(FullAndParallelConnectionElaboration, ParallelParameterEqualWidth) {
  ExpectConnectionAccepted(
      " #(parameter W = 4)(input [W-1:0] a, output [3:0] b)", "(a => b) = 5;");
}

TEST(FullAndParallelConnectionElaboration,
     ParallelSelectsMeasuredByASpecparamOfEqualWidth) {
  ExpectConnectionAccepted(kGuardedPorts,
                           "specparam W = 3; (a[0+:W] => b[2:0]) = 5;");
  ExpectConnectionAccepted(kGuardedPorts,
                           "specparam H = 2; (a[H:0] => b[2:0]) = 5;");
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelSelectsMeasuredByASpecparamWidthMismatch) {
  ExpectParallelWidthReported(kGuardedPorts,
                              "specparam W = 2; (a[0+:W] => b[2:0]) = 5;");
  ExpectParallelWidthReported(kGuardedPorts,
                              "specparam H = 1; (a[H:0] => b[2:0]) = 5;");
}

TEST(FullAndParallelConnectionElaboration,
     FullMixedWidthSourcesAndDestinations) {
  ExpectConnectionAccepted("(input s, input [7:0] a, output [3:0] b, output y)",
                           "(s, a *> b, y) = 5;");
}

TEST(FullAndParallelConnectionElaboration, MultiplexerExampleElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module mux8(in1, in2, s, q);\n"
      "  output [7:0] q;\n"
      "  input [7:0] in1, in2;\n"
      "  input s;\n"
      "  specify\n"
      "    (in1 => q) = (3, 4);\n"
      "    (in2 => q) = (2, 3);\n"
      "    (s *> q) = 1;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

std::string OverriddenWidthDesign(int default_width, int override_width) {
  return "module m #(parameter W = " + std::to_string(default_width) +
         ")(input [W-1:0] a, output [3:0] b);\n"
         "  specify\n"
         "    (a => b) = 5;\n"
         "  endspecify\n"
         "endmodule\n"
         "module top;\n"
         "  logic [7:0] a;\n"
         "  wire [3:0] b;\n"
         "  m #(.W(" +
         std::to_string(override_width) +
         ")) u(.a(a), .b(b));\n"
         "endmodule\n";
}

TEST(FullAndParallelConnectionElaboration,
     ParallelParameterOverriddenToEqualWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(OverriddenWidthDesign(8, 4), f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelParameterOverriddenToUnequalWidth) {
  ElabFixture f;
  ElaborateSrc(OverriddenWidthDesign(4, 8), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelBitToParameterWideDestination) {
  ExpectParallelWidthReported(
      " #(parameter W = 4)(input [W-1:0] a, output [W-1:0] y)",
      "(a[0] => y) = 1;");
}

TEST(FullAndParallelConnectionElaboration,
     ParallelPartSelectToParameterWideDestination) {
  ExpectConnectionAccepted(
      " #(parameter W = 4)(input [7:0] a, output [W-1:0] y)",
      "(a[3:0] => y) = 1;");
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelPartSelectToParameterWideDestination) {
  ExpectParallelWidthReported(
      " #(parameter W = 4)(input [7:0] a, output [W-1:0] y)",
      "(a[2:0] => y) = 1;");
}

TEST(FullAndParallelConnectionElaboration,
     ParallelWidthsTakeEveryKindOfParameter) {
  ExpectConnectionAccepted(
      " #(parameter W = 4, localparam H = W - 1)"
      "(input [H:0] a, output [3:0] b)",
      "(a => b) = 5;");
  ExpectConnectionAccepted(
      " #(parameter type T = logic [3:0])(input T a, output [3:0] b)",
      "(a => b) = 5;");
  ExpectParallelWidthReported(
      " #(parameter type T = logic [3:0])(input T a, output [4:0] b)",
      "(a => b) = 5;");
}

void ExpectWidthsJudged(const std::string& before, const std::string& equal,
                        const std::string& unequal) {
  SCOPED_TRACE(equal);
  {
    ElabFixture f;
    ASSERT_NE(
        ElaborateSrc(before + ConnectionModule(equal, "(a => y) = 1;"), f),
        nullptr);
    EXPECT_FALSE(f.has_errors);
  }
  ElabFixture f;
  ElaborateSrc(before + ConnectionModule(unequal, "(a => y) = 1;"), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            4, "30.4.5"));
}

TEST(FullAndParallelConnectionElaboration,
     ParallelWidthsOfNamedTypesAreMeasured) {
  ExpectWidthsJudged("typedef logic [7:0] t;\n", "(input t a, output [7:0] y)",
                     "(input t a, output [3:0] y)");
  ExpectWidthsJudged("package p; typedef logic [7:0] t; endpackage\n",
                     "(input p::t a, output [7:0] y)",
                     "(input p::t a, output [3:0] y)");
  ExpectWidthsJudged("typedef struct packed {logic [3:0] a, b;} t;\n",
                     "(input t a, output [7:0] y)",
                     "(input t a, output [3:0] y)");
  ExpectWidthsJudged("typedef enum logic [1:0] {A, B} t;\n",
                     "(input t a, output [1:0] y)", "(input t a, output y)");
}

TEST(FullAndParallelConnectionElaboration,
     ParallelWidthsTakeParametersOfAPackageOrTheUnit) {
  ExpectWidthsJudged("package p; parameter W = 4; endpackage\n",
                     "(input [p::W-1:0] a, output [3:0] y)",
                     "(input [p::W-1:0] a, output [4:0] y)");
  ExpectWidthsJudged("parameter W = 4;\n", "(input [W-1:0] a, output [3:0] y)",
                     "(input [W-1:0] a, output [4:0] y)");
}

std::string BodyDeclaredModule(const std::string& header,
                               const std::string& declarations) {
  return "module m" + header + ";\n  " + declarations +
         "\n  specify (a => y) = 1; endspecify\nendmodule\n";
}

void ExpectBodyWidthsJudged(const std::string& header, const std::string& equal,
                            const std::string& unequal) {
  SCOPED_TRACE(header + equal);
  {
    ElabFixture f;
    ASSERT_NE(ElaborateSrc(BodyDeclaredModule(header, equal), f), nullptr);
    EXPECT_FALSE(f.has_errors);
  }
  ElabFixture f;
  ElaborateSrc(BodyDeclaredModule(header, unequal), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
}

TEST(FullAndParallelConnectionElaboration,
     ParallelWidthsOfPortsDeclaredInTheBody) {
  ExpectBodyWidthsJudged("(a, y)",
                         "parameter W = 4; input [W-1:0] a; output [3:0] y;",
                         "parameter W = 5; input [W-1:0] a; output [3:0] y;");
  ExpectBodyWidthsJudged("(.p(a), .q(y))",
                         "parameter W = 4; input [W-1:0] a; output [3:0] y;",
                         "parameter W = 5; input [W-1:0] a; output [3:0] y;");
  ExpectBodyWidthsJudged(
      "(.p(a), .q(y))",
      "parameter W = 4; input [3:0] a; output [W-1:0] y; reg [W-1:0] y;",
      "parameter W = 5; input [3:0] a; output [W-1:0] y; reg [W-1:0] y;");
}

std::string SpecparamOfAParameterDesign(int width) {
  return "module m #(parameter W = " + std::to_string(width) +
         ")(input [7:0] a, output [3:0] y);\n"
         "  specparam H = W - 1;\n"
         "  specify (a[H:0] => y) = 1; endspecify\n"
         "endmodule\n";
}

TEST(FullAndParallelConnectionElaboration,
     ParallelSelectMeasuredByASpecparamOfAParameter) {
  ElabFixture f;
  ASSERT_NE(ElaborateSrc(SpecparamOfAParameterDesign(4), f), nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelSelectMeasuredByASpecparamOfAParameter) {
  ElabFixture f;
  ElaborateSrc(SpecparamOfAParameterDesign(5), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
}

void ExpectSelectBoundJudged(const std::string& before,
                             const std::string& bound) {
  SCOPED_TRACE(before + bound);
  const std::string kPath = "(a[" + bound + ":0] => y) = 1;";
  {
    ElabFixture f;
    ASSERT_NE(
        ElaborateSrc(
            before + ConnectionModule("(input [7:0] a, output [2:0] y)", kPath),
            f),
        nullptr);
    EXPECT_FALSE(f.has_errors);
  }
  ElabFixture f;
  ElaborateSrc(
      before + ConnectionModule("(input [7:0] a, output [3:0] y)", kPath), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            4, "30.4.5"));
}

TEST(FullAndParallelConnectionElaboration,
     ParallelSelectsMeasuredByAnEnumerationName) {
  ExpectSelectBoundJudged("typedef enum {A, B, C} e;\n", "C");
  ExpectSelectBoundJudged("package p; typedef enum {A, B, C} e; endpackage\n",
                          "p::C");
  ExpectSelectBoundJudged(
      "package p; typedef enum {A, B, C} e; endpackage import p::*;\n", "C");
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelSelectMeasuredByAnEnumerationNameOfTheModule) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input [7:0] a, output [3:0] y);\n"
      "  enum {A, B, C} state;\n"
      "  specify (a[C:0] => y) = 1; endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
}

constexpr char kEightWideLeaf[] =
    "module m #(parameter W = 8)(input [W-1:0] a, output [3:0] b);\n"
    "  specify\n"
    "    (a => b) = 5;\n"
    "  endspecify\n"
    "endmodule\n";

TEST(FullAndParallelConnectionElaboration,
     ParallelWidthsTakeADefparamOrAGenvar) {
  for (const char* const kInstance :
       {"  m u(.a(a), .b(b));\n  defparam u.W = 4;\n",
        "  for (genvar i = 4; i < 5; i++) begin : g\n"
        "    m #(i) u(.a(a), .b(b));\n  end\n"}) {
    SCOPED_TRACE(kInstance);
    ElabFixture f;
    ASSERT_NE(ElaborateSrc(std::string(kEightWideLeaf) +
                               "module top;\n  wire [3:0] a, b;\n" + kInstance +
                               "endmodule\n",
                           f),
              nullptr);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelWidthIsReportedOnceForManyInstances) {
  ElabFixture f;
  ElaborateSrc(std::string(kEightWideLeaf) +
                   "module top;\n"
                   "  wire [4:0] a;\n"
                   "  wire [3:0] b, c, d;\n"
                   "  m #(4) u(.a(a[3:0]), .b(b));\n"
                   "  m #(5) v(.a(a), .b(c));\n"
                   "  m #(5) w(.a(a), .b(d));\n"
                   "endmodule\n",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            3, "30.4.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(FullAndParallelConnectionElaboration,
     ErrorParallelPathsOfOneLineAreEachReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input [3:0] a, b, output [2:0] y);\n"
      "  specify (a => y) = 1; (b => y) = 2; endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parallel path source and destination must have "
                            "equal bit widths",
                            2, "30.4.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

constexpr char kNotOneToOne[] =
    "parallel path '=>' requires a single source and destination terminal";

constexpr char kUnequalWidths[] =
    "parallel path source and destination must have equal bit widths";

TEST(FullAndParallelConnectionElaboration,
     AParallelPathToTwoDestinationsHasNoWidthReport) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      ConnectionModule("(input [7:0] a, output [3:0] b, c)",
                       "(a => b, c) = 5;"),
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNotOneToOne, 3, "30.4.5"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kUnequalWidths, 3, "30.4.5"));
}

TEST(FullAndParallelConnectionElaboration,
     AParallelPathFromAConcatenationHasNoWidthReport) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      ConnectionModule("(input [7:0] a, output [3:0] b)", "({a, a} => b) = 5;"),
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "path terminals are listed with commas alone; a "
                            "concatenation is no specify terminal",
                            3, "A.7.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNotOneToOne, 3, "30.4.5"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kUnequalWidths, 3, "30.4.5"));
}

}  // namespace
