#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::vector<const Diagnostic*> ElabSeverityReports(
    const DiagnosticView& diags) {
  std::vector<const Diagnostic*> reports;
  for (const size_t kIndex : diags.Matching([](const Diagnostic& diag) {
         return diag.subclause == "20.10.1";
       })) {
    reports.push_back(&diags[kIndex]);
  }
  return reports;
}

TEST(ElabSeverityTask, FatalBlocksSimulation) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  $fatal(0, \"abort\");\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "elaboration FATAL in scope 'm': abort", 2,
                            "20.10.1"));
}

TEST(ElabSeverityTask, WarningDoesNotBlockSimulation) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  $warning(\"heads up\");\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
}

TEST(ElabSeverityTask, InfoDoesNotBlockSimulation) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  $info(\"hello\");\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
}

TEST(ElabSeverityTask, NoTaskKeepsSimulationUnblocked) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
}

TEST(ElabSeverityTask, NonConstantArgumentRejected) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  $error(\"x=%0d\", x);\n"
      "endmodule\n",
      ef);
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "argument to $error must be a constant expression",
                            3, "20.10.1"));
}

TEST(ElabSeverityTask, ConstantArgumentAccepted) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter int P = 7;\n"
      "  $info(\"p=%0d\", P);\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(ef.has_errors);
}

TEST(ElabSeverityTask, GenerateIfFalseBranchSkipsTask) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter int FAIL = 0;\n"
      "  if (FAIL) begin\n"
      "    $error(\"never\");\n"
      "  end\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
}

TEST(ElabSeverityTask, GenerateIfTrueBranchExecutesFatal) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter int FAIL = 1;\n"
      "  if (FAIL) begin\n"
      "    $fatal(1, \"reached\");\n"
      "  end\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "elaboration FATAL in scope 'm.genblk1': reached",
                            4, "20.10.1"));
}

TEST(ElabSeverityTask, GenerateIfElseExecutesOnlyTaken) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter int PICK = 0;\n"
      "  if (PICK) begin\n"
      "    $fatal(1);\n"
      "  end else begin\n"
      "    $info(\"ok\");\n"
      "  end\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
}

TEST(ElabSeverityTask, ErrorDoesNotAbortElaboration) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  $error(\"keep going\");\n"
      "  wire after_error;\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  ASSERT_FALSE(design->top_modules.empty());
  bool found = false;
  for (const auto& net : design->top_modules[0]->nets) {
    if (net.name == "after_error") {
      found = true;
      break;
    }
  }
  EXPECT_TRUE(found);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "elaboration ERROR in scope 'm': keep going", 2,
                            "20.10.1"));
}

TEST(ElabSeverityTask, MessageRecordsCallSiteFileAndLine) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  $error(\"here\");\n"
      "endmodule\n",
      ef);
  const std::vector<const Diagnostic*> kReports =
      ElabSeverityReports(ef.diag.Diagnostics());
  ASSERT_EQ(kReports.size(), 1u);
  EXPECT_EQ(ef.mgr.FilePath(kReports[0]->loc.file_id), "<test>");
  EXPECT_EQ(kReports[0]->loc.line, 2u);
  EXPECT_EQ(kReports[0]->message, "elaboration ERROR in scope 'm': here");
}

TEST(ElabSeverityTask, NoUserMessageLeavesBodyEmpty) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  $info;\n"
      "endmodule\n",
      ef);
  const std::vector<const Diagnostic*> kReports =
      ElabSeverityReports(ef.diag.Diagnostics());
  ASSERT_EQ(kReports.size(), 1u);
  EXPECT_EQ(kReports[0]->message, "elaboration INFO in scope 'm': ");
  EXPECT_EQ(kReports[0]->loc.line, 2u);
}

TEST(ElabSeverityTask, GenerateForZeroIterationsSkipsTask) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  for (genvar i = 0; i < 0; i++) begin\n"
      "    $fatal(1, \"never\");\n"
      "  end\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
}

TEST(ElabSeverityTask, GenerateForExecutesTaskOnIteration) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  for (genvar i = 0; i < 1; i++) begin\n"
      "    $fatal(1, \"reached\");\n"
      "  end\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(ReportedError(
      ef.diag.Diagnostics(),
      "elaboration FATAL in scope 'm.genblk1[0]': reached", 3, "20.10.1"));
}

TEST(ElabSeverityTask, ConstantBinaryExpressionArgumentAccepted) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter int A = 3;\n"
      "  parameter int B = 4;\n"
      "  $info(\"sum=%0d\", A + B);\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(ef.has_errors);
}

TEST(ElabSeverityTask, ConstantFunctionCallArgumentAccepted) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter logic [7:0] P = 8'd5;\n"
      "  $info(\"w=%0d\", $bits(P));\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(ef.has_errors);
}

TEST(ElabSeverityTask, NonConstantArgInFatalRejected) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  $fatal(1, \"x=%0d\", x);\n"
      "endmodule\n",
      ef);
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "argument to $fatal must be a constant expression",
                            3, "20.10.1"));
}

TEST(ElabSeverityTask, FatalInsideProcedureDoesNotBlockSimulation) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  initial $fatal(1, \"runtime\");\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(ef.has_errors);
  EXPECT_FALSE(design->simulation_blocked);
  EXPECT_TRUE(ElabSeverityReports(ef.diag.Diagnostics()).empty());
}

TEST(ElabSeverityTask, GenerateCaseSelectedBranchExecutesFatal) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter int SEL = 1;\n"
      "  case (SEL)\n"
      "    0: begin $info(\"zero\"); end\n"
      "    1: begin $fatal(1, \"one\"); end\n"
      "  endcase\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "elaboration FATAL in scope 'm.genblk1': one", 5,
                            "20.10.1"));
  EXPECT_EQ(ElabSeverityReports(ef.diag.Diagnostics()).size(), 1u);
}

TEST(ElabSeverityTask, GenerateCaseUnselectedBranchSkipsTask) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  parameter int SEL = 0;\n"
      "  case (SEL)\n"
      "    1: begin $fatal(1, \"one\"); end\n"
      "    default: begin $info(\"picked default\"); end\n"
      "  endcase\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(), "': picked default", 5,
                              "20.10.1"));
  EXPECT_EQ(ElabSeverityReports(ef.diag.Diagnostics()).size(), 1u);
}

TEST(ElabSeverityTask, LocalparamArgumentAccepted) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  localparam int LP = 12;\n"
      "  $info(\"lp=%0d\", LP);\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(ef.has_errors);
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 'm': lp=12", 3,
                              "20.10.1"));
}

TEST(ElabSeverityTask, GenvarInCompoundArgAcceptedAndFatalExecutes) {
  ElabFixture ef;
  auto* design = Elaborate(
      "module m;\n"
      "  for (genvar i = 0; i < 1; i++) begin\n"
      "    $fatal(1, \"idx=%0d\", i + 1);\n"
      "  end\n"
      "endmodule\n",
      ef);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(), "idx=1", 3, "20.10.1"));
  EXPECT_FALSE(ReportedError(ef.diag.Diagnostics(),
                             "argument to $fatal must be a constant expression",
                             3, "20.10.1"));
  EXPECT_TRUE(design->simulation_blocked);
}

TEST(ElabSeverityTask, NonConstantStillRejectedAfterGenerateFor) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  for (genvar i = 0; i < 1; i++) begin\n"
      "    $info(\"ok %0d\", i);\n"
      "  end\n"
      "  logic [7:0] y;\n"
      "  $error(\"y=%0d\", y);\n"
      "endmodule\n",
      ef);
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "argument to $error must be a constant expression",
                            6, "20.10.1"));
}

TEST(ElabSeverityTask, ErrorAndFatalAreReportedAsErrors) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  $error(\"oops\");\n"
      "  $fatal(1, \"boom\");\n"
      "endmodule\n",
      ef);
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "elaboration ERROR in scope 'm': oops", 2,
                            "20.10.1"));
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "elaboration FATAL in scope 'm': boom", 3,
                            "20.10.1"));
}

TEST(ElabSeverityTask, WarningAndInfoAreReportedAsWarnings) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  $warning(\"careful\");\n"
      "  $info(\"fyi\");\n"
      "endmodule\n",
      ef);
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration WARNING in scope 'm': careful", 2,
                              "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 'm': fyi", 3,
                              "20.10.1"));
  EXPECT_FALSE(ef.diag.HasErrors());
}

TEST(ElabSeverityTask, MessageFormatsItsConstantArguments) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  parameter P = 5;\n"
      "  $warning(\"P=%0d h=%h\", P, 8'hab);\n"
      "endmodule\n",
      ef);
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration WARNING in scope 'm': P=5 h=ab", 3,
                              "20.10.1"));
}

TEST(ElabSeverityTask, MessageSizesADecimalByTheArgumentsWidth) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  parameter logic [3:0] P = 5;\n"
      "  $info(\"[%d]\", P);\n"
      "endmodule\n",
      ef);
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 'm': [ 5]", 3,
                              "20.10.1"));
}

TEST(ElabSeverityTask, MessageFormatsAnArgumentWiderThanSixtyFourBits) {
  ElabFixture ef;
  Elaborate(
      "module m;\n"
      "  $info(\"%h\", 72'h12_3456789a_bcdef012);\n"
      "endmodule\n",
      ef);
  EXPECT_TRUE(ReportedWarning(
      ef.diag.Diagnostics(),
      "elaboration INFO in scope 'm': 123456789abcdef012", 2, "20.10.1"));
}

TEST(ElabSeverityTask,
     AnErrorInANonTopInstanceAndItsGenerateBlockBlocksSimulation) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "module sub;\n"
      "  $error(\"sub-level\");\n"
      "  if (1) begin : gb\n"
      "    $error(\"sub-generate\");\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  sub u();\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(
      ReportedError(ef.diag.Diagnostics(), "': sub-level", 2, "20.10.1"));
  EXPECT_TRUE(
      ReportedError(ef.diag.Diagnostics(), "': sub-generate", 4, "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 2u);
}

std::vector<std::string> ElabMessagesOf(const std::string& item) {
  SCOPED_TRACE(item);
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  parameter logic [7:0] P = 5;\n"
      "  parameter logic [7:0] Q = 12;\n"
      "  logic v;\n" +
          item + "\nendmodule\n",
      ef, "t");
  std::vector<std::string> messages;
  for (const Diagnostic* report : ElabSeverityReports(ef.diag.Diagnostics())) {
    messages.push_back(report->message);
  }
  return messages;
}

using Messages = std::vector<std::string>;

TEST(ElabSeverityTask, AMessageHoldsTheCharactersOfItsLiteral) {
  EXPECT_EQ(ElabMessagesOf("$info(\"\"\"say \"hi\" now\"\"\");"),
            Messages{"elaboration INFO in scope 't': say \"hi\" now"});
  EXPECT_EQ(ElabMessagesOf("$warning(\"\"\"\"P\"=%0d\"\"\", P);"),
            Messages{"elaboration WARNING in scope 't': \"P\"=5"});
  EXPECT_EQ(ElabMessagesOf("$error(\"\"\"a\nb\"\"\");"),
            Messages{"elaboration ERROR in scope 't': a\nb"});
  EXPECT_EQ(ElabMessagesOf("$fatal(1, \"\"\"\\101\\x42\"\"\");"),
            Messages{"elaboration FATAL in scope 't': AB"});
}

TEST(ElabSeverityTask, AMessageWithANonConstantArgumentKeepsItsCharacters) {
  EXPECT_EQ(ElabMessagesOf("$info(\"a\\tb %0d\", v);"),
            (Messages{"argument to $info must be a constant expression",
                      "elaboration INFO in scope 't': a\tb %0d"}));
  EXPECT_EQ(ElabMessagesOf("$info(v, \"end\");"),
            (Messages{"argument to $info must be a constant expression",
                      "elaboration INFO in scope 't': end"}));
}

TEST(ElabSeverityTask, AMessageHoldsEveryArgumentInOrder) {
  EXPECT_EQ(ElabMessagesOf("$info(\"a=%0d\", P, \" b=%0d\", Q, \".\");"),
            Messages{"elaboration INFO in scope 't': a=5 b=12."});
  EXPECT_EQ(ElabMessagesOf("$info(P);"),
            Messages{"elaboration INFO in scope 't':   5"});
  EXPECT_EQ(ElabMessagesOf("$fatal(0, \"P=\", P, Q);"),
            Messages{"elaboration FATAL in scope 't': P=  5 12"});
}

TEST(ElabSeverityTask, AnEmptyArgumentIsASpaceInTheMessage) {
  EXPECT_EQ(ElabMessagesOf("$info(\"a\", , \"b\");"),
            Messages{"elaboration INFO in scope 't': a b"});
  EXPECT_EQ(ElabMessagesOf("$info(, \"a\");"),
            Messages{"elaboration INFO in scope 't':  a"});
  EXPECT_EQ(ElabMessagesOf("$info(\"a\", );"),
            Messages{"elaboration INFO in scope 't': a "});
}

TEST(ElabSeverityTask, AFormatSpecificationWithoutAnArgumentIsReported) {
  for (const char* call :
       {"$info(\"%0d\");", "$info(\"%0d\", , P);", "$info(\"%0d %0d\", P);"}) {
    ElabFixture ef;
    ElaborateSrc(std::string("module t;\n  parameter int P = 5;\n  ") + call +
                     "\nendmodule\n",
                 ef, "t");
    EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                                "$info: a string literal has more format "
                                "specifications than arguments after it",
                                3, "21.2.1"))
        << call;
  }
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  parameter int P = 5;\n"
      "  $info(\"%0d %%\", P, P);\n"
      "endmodule\n",
      ef, "t");
  EXPECT_EQ(ef.diag.Diagnostics().size(), 1u);
}

TEST(ElabSeverityTask, AMessageInNestedGenerateBlocksNamesEachBlock) {
  EXPECT_EQ(ElabMessagesOf("if (1) begin : a_\n"
                           "  for (genvar i = 2; i < 3; i++) begin : b\n"
                           "    if (1) begin $info(\"x\"); end\n"
                           "  end\n"
                           "end"),
            Messages{"elaboration INFO in scope 't.a_.b[2].genblk1': x"});
}

TEST(ElabSeverityTask, AnErrorInAnInterfaceProgramAndCheckerBlocksSimulation) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "interface I;\n"
      "  $error(\"in-interface\");\n"
      "endinterface\n"
      "program G;\n"
      "  $error(\"in-program\");\n"
      "endprogram\n"
      "checker c;\n"
      "  $error(\"in-checker\");\n"
      "endchecker\n"
      "module t;\n"
      "  I i();\n"
      "  G g();\n"
      "  c c1();\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(
      ReportedError(ef.diag.Diagnostics(), "': in-interface", 2, "20.10.1"));
  EXPECT_TRUE(
      ReportedError(ef.diag.Diagnostics(), "': in-program", 5, "20.10.1"));
  EXPECT_TRUE(
      ReportedError(ef.diag.Diagnostics(), "': in-checker", 8, "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 3u);
}

TEST(ElabSeverityTask, AFatalInAInterfaceBlocksSimulation) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "interface I;\n"
      "  $fatal(1, \"stop-here\");\n"
      "endinterface\n"
      "module t;\n"
      "  I i();\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(
      ReportedError(ef.diag.Diagnostics(), "': stop-here", 2, "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 1u);
}

TEST(ElabSeverityTask, AFatalInAProgramBlocksSimulation) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "program G;\n"
      "  $fatal(1, \"stop-here\");\n"
      "endprogram\n"
      "module t;\n"
      "  G g();\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(
      ReportedError(ef.diag.Diagnostics(), "': stop-here", 2, "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 1u);
}

TEST(ElabSeverityTask, AFatalInACheckerBlocksSimulation) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "checker c;\n"
      "  $fatal(1, \"stop-here\");\n"
      "endchecker\n"
      "module t;\n"
      "  c c1();\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(
      ReportedError(ef.diag.Diagnostics(), "': stop-here", 2, "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 1u);
}

TEST(ElabSeverityTask, AFatalInANonTopModuleBlocksSimulation) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "module sub;\n"
      "  $fatal(1, \"stop-here\");\n"
      "endmodule\n"
      "module t;\n"
      "  sub u();\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->simulation_blocked);
  EXPECT_TRUE(
      ReportedError(ef.diag.Diagnostics(), "': stop-here", 2, "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 1u);
}

TEST(ElabSeverityTask,
     AWarningAndInfoInAnInterfaceProgramAndCheckerLeaveSimulationOpen) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "interface I;\n"
      "  $warning(\"in-interface\");\n"
      "endinterface\n"
      "program G;\n"
      "  $info(\"in-program\");\n"
      "endprogram\n"
      "checker c;\n"
      "  $warning(\"in-checker\");\n"
      "endchecker\n"
      "module t;\n"
      "  I i();\n"
      "  G g();\n"
      "  c c1();\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "': in-interface", 2, "20.10.1"));
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "': in-program", 5, "20.10.1"));
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "': in-checker", 8, "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 0u);
}

TEST(ElabSeverityTask, AParameterCheckRunsForEachInstanceItSelects) {
  ElabFixture ef;
  ElaborateSrc(
      "module test #(N = 1) (input [N-1:0] in, output [N-1:0] out);\n"
      "  if ((N < 1) || (N > 8))\n"
      "    $error(\"Parameter N has an invalid value of %0d\", N);\n"
      "  assign out = in;\n"
      "endmodule\n"
      "module t;\n"
      "  logic [8:0] a;\n"
      "  logic [3:0] b;\n"
      "  test #(.N(9)) x(a, a);\n"
      "  test #(.N(4)) y(b, b);\n"
      "  test #(.N(0)) z(b[0], b[1]);\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "': Parameter N has an invalid value of 9", 3,
                            "20.10.1"));
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "': Parameter N has an invalid value of 0", 3,
                            "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 2u);
}

TEST(ElabSeverityTask, ALoopRunsTheTaskOnceForEachIteration) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  for (genvar i = 0; i < 3; i++) begin : L\n"
      "    $info(\"iteration %0d\", i);\n"
      "  end\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "': iteration 0", 3, "20.10.1"));
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "': iteration 1", 3, "20.10.1"));
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "': iteration 2", 3, "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 0u);
}

TEST(ElabSeverityTask, DISABLED_AMessageNamesTheInstancePathNotTheDefinition) {
  ElabFixture ef;
  ElaborateSrc(
      "interface I;\n"
      "  $info(\"i\");\n"
      "endinterface\n"
      "checker c;\n"
      "  $info(\"c\");\n"
      "endchecker\n"
      "module sub;\n"
      "  $info(\"s\");\n"
      "  if (1) begin : gb\n"
      "    $info(\"g\");\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  I i();\n"
      "  c c1();\n"
      "  sub u();\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.i': i", 2,
                              "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.c1': c", 5,
                              "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.u': s", 8,
                              "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.u.gb': g", 10,
                              "20.10.1"));
}

TEST(ElabSeverityTask, AMessageInAGenerateLoopIterationNamesItWithBrackets) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  for (genvar i = 0; i < 2; i++) begin\n"
      "    $info(\"hi %0d\", i);\n"
      "  end\n"
      "  for (genvar j = 0; j < 1; j++) begin : L\n"
      "    $info(\"named\");\n"
      "  end\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.genblk1[0]': hi 0",
                              3, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.genblk1[1]': hi 1",
                              3, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.L[0]': named", 6,
                              "20.10.1"));
}

TEST(ElabSeverityTask, AMessageNamesTheScopeAndTheCellOfItsCall) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  $info(\"[%m][%l]\");\n"
      "  $warning(\"[%M][%L]\");\n"
      "  $error(\"[%m][%l]\");\n"
      "  $fatal(1, \"[%m][%l]\");\n"
      "  if (1) begin : g\n"
      "    $info(\"[%m][%l] %0d\", 7);\n"
      "  end\n"
      "  for (genvar i = 0; i < 2; i++) begin : L\n"
      "    $info(\"at %m\");\n"
      "  end\n"
      "endmodule\n",
      ef, "t");
  const DiagnosticView kDiags = ef.diag.Diagnostics();
  EXPECT_TRUE(ReportedWarning(kDiags, "': [t][work.t]", 2, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(kDiags, "': [t][work.t]", 3, "20.10.1"));
  EXPECT_TRUE(ReportedError(kDiags, "': [t][work.t]", 4, "20.10.1"));
  EXPECT_TRUE(ReportedError(kDiags, "': [t][work.t]", 5, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(kDiags, "': [t.g][work.t] 7", 7, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(kDiags, "': at t.L[0]", 10, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(kDiags, "': at t.L[1]", 10, "20.10.1"));
}

TEST(ElabSeverityTask, AConstantTimeIsShownInTheDefaultTimeFormat) {
  struct Case {
    std::string scale;
    std::string shown;
  };
  for (const Case& each :
       {Case{.scale = "timeunit 1ns; timeprecision 1ps;", .shown = "5000"},
        Case{.scale = "timeunit 10ns; timeprecision 100ps;", .shown = "500"},
        Case{.scale = "timeunit 1ns; timeprecision 1ns;", .shown = "5"}}) {
    ElabFixture ef;
    ElaborateSrc("module t;\n  " + each.scale +
                     "\n"
                     "  $info(\"[%t][%0t]\", 5, 5);\n"
                     "endmodule\n",
                 ef, "t");
    EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                                "': [" +
                                    std::string(20 - each.shown.size(), ' ') +
                                    each.shown + "][" + each.shown + "]",
                                3, "20.10.1"))
        << each.scale;
  }
}

TEST(ElabSeverityTask, AConstantIsShownAsAPatternByItsSingularValue) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  $info(\"[%p][%p]\", 8'd5, \"ab\");\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "': [5][\"ab\"]", 2, "20.10.1"));
}

TEST(ElabSeverityTask, EachSpecificationOfAMessageTakesItsOwnArgument) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  $info(\"%v=%0d %s %3h\", 1'b1, 7, \"ab\", 8'hc);\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "=7 ab 00c", 2, "20.10.1"));
}

TEST(ElabSeverityTask,
     DISABLED_AConstantFunctionReachingATaskNamesTheScopeItIsFoldedIn) {
  ElabFixture ef;
  ElaborateSrc(
      "module sub;\n"
      "  function automatic int cf(int x);\n"
      "    if (x > 3) $warning(\"big %0d\", x);\n"
      "    return x;\n"
      "  endfunction\n"
      "  localparam int P = cf(5);\n"
      "endmodule\n"
      "module t;\n"
      "  sub u();\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration WARNING in scope 't.u': big 5", 3,
                              "20.10.1"));
}

TEST(ElabSeverityTask, AVariableArgumentToAWarningOrInfoIsReported) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  $warning(\"x=%0d\", x);\n"
      "  $info(\"%0d\", x);\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(ReportedError(
      ef.diag.Diagnostics(),
      "argument to $warning must be a constant expression", 3, "20.10.1"));
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "argument to $info must be a constant expression",
                            4, "20.10.1"));
}

TEST(ElabSeverityTask, AUserConstantFunctionIsAnAcceptedArgument) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  function automatic int dbl(int a);\n"
      "    return 2 * a;\n"
      "  endfunction\n"
      "  $info(\"dbl=%0d\", dbl(3));\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't': dbl=6", 5,
                              "20.10.1"));
  EXPECT_EQ(ef.diag.ErrorCount(), 0u);
}

TEST(ElabSeverityTask,
     DISABLED_AFunctionReadingAVariableIsReportedAsAnArgument) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  int v;\n"
      "  function int rd();\n"
      "    return v;\n"
      "  endfunction\n"
      "  $info(\"%0d\", rd());\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(),
                            "argument to $info must be a constant expression",
                            6, "20.10.1"));
}

TEST(ElabSeverityTask,
     ATaskInsideAProcedureOfAGenerateBlockTaskFunctionOrFinalStaysRunTime) {
  ElabFixture ef;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  if (1) begin : g\n"
      "    initial $fatal(1, \"a\");\n"
      "  end\n"
      "  task tk();\n"
      "    $fatal(1, \"b\");\n"
      "  endtask\n"
      "  function int fn();\n"
      "    $error(\"c\");\n"
      "    return 0;\n"
      "  endfunction\n"
      "  final $error(\"d\");\n"
      "endmodule\n",
      ef, "t");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(design->simulation_blocked);
  EXPECT_EQ(ef.diag.ErrorCount(), 0u);
}

}  // namespace
