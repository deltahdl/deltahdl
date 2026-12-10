#include <gtest/gtest.h>

#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_captured_output.h"
#include "helpers_severity_reports.h"
#include "simulator/lowerer.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/sva_engine_sequences.h"

using namespace delta;

namespace {

TEST(SeveritySystemTaskSim, SeverityLevelValues) {
  EXPECT_EQ(static_cast<int>(AssertionSeverity::kInfo), 0);
  EXPECT_EQ(static_cast<int>(AssertionSeverity::kWarning), 1);
  EXPECT_EQ(static_cast<int>(AssertionSeverity::kError), 2);
  EXPECT_EQ(static_cast<int>(AssertionSeverity::kFatal), 3);
}

TEST(SeveritySystemTaskSim, SeverityToString) {
  EXPECT_EQ(SeverityToString(AssertionSeverity::kInfo), "INFO");
  EXPECT_EQ(SeverityToString(AssertionSeverity::kWarning), "WARNING");
  EXPECT_EQ(SeverityToString(AssertionSeverity::kError), "ERROR");
  EXPECT_EQ(SeverityToString(AssertionSeverity::kFatal), "FATAL");
}

TEST(SeveritySystemTaskSim, FatalAllValidFinishNumbersStop) {
  for (int fn = 0; fn <= 2; ++fn) {
    SimFixture f;
    auto src =
        "module t;\n"
        "  initial $fatal(" +
        std::to_string(fn) +
        ", \"x\");\n"
        "endmodule\n";
    ReportedRun run = RunReported(src, f);
    EXPECT_TRUE(f.ctx.StopRequested())
        << "finish_number " << fn << " must trigger implicit $finish";
    EXPECT_EQ(SeverityMessages(run.reports), "FATAL: x\n")
        << "finish_number " << fn;
  }
}

TEST(SeveritySystemTaskSim, ErrorRecordsButContinues) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    $error(\"oops\");\n"
      "    x = 8'd9;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(SeverityMessages(run.reports), "ERROR: oops\n");
  EXPECT_FALSE(f.ctx.StopRequested());
  auto* var = f.ctx.FindVariable("x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 9u);
}

TEST(SeveritySystemTaskSim, WarningRecordsAndContinues) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial $warning(\"careful\");\n"
      "endmodule\n",
      f);
  EXPECT_EQ(SeverityMessages(run.reports), "WARNING: careful\n");
  EXPECT_FALSE(f.ctx.StopRequested());
}

TEST(SeveritySystemTaskSim, InfoRecordsAndContinues) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial $info(\"fyi\");\n"
      "endmodule\n",
      f);
  EXPECT_EQ(SeverityMessages(run.reports), "INFO: fyi\n");
  EXPECT_FALSE(f.ctx.StopRequested());
}

TEST(SeveritySystemTaskSim, SeverityCapturesSimulationTime) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial begin\n"
      "    #5 $error(\"late\");\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_EQ(run.reports.size(), 1u);
  EXPECT_EQ(run.reports[0].severity, "ERROR");
  EXPECT_EQ(run.reports[0].time, 5u);
}

TEST(SeveritySystemTaskSim, ErrorWithFormatArgsRendersDisplaySyntax) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  logic [7:0] v;\n"
                             "  initial begin\n"
                             "    v = 8'd7;\n"
                             "    $error(\"v=%0d\", v);\n"
                             "  end\n"
                             "endmodule\n"),
            "ERROR: v=7\n");
}

TEST(SeveritySystemTaskSim, FatalFinishNumberTwoEmitsFullFinishDiagnostic) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial $fatal(2, \"boom\");\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  CaptureStdout();
  f.scheduler.Run();
  std::string out = GetCapturedStdout();
  EXPECT_EQ(out,
            "$finish at time 0\n"
            "$finish: memory and CPU time statistics unavailable\n");
  EXPECT_TRUE(f.ctx.StopRequested());
}

TEST(SeveritySystemTaskSim, FatalFinishNumberOneEmitsTimeBannerOnly) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial #3 $fatal(1, \"boom\");\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  CaptureStdout();
  f.scheduler.Run();
  std::string out = GetCapturedStdout();
  EXPECT_EQ(out, "$finish at time 3\n");
}

TEST(SeveritySystemTaskSim, FatalFinishNumberZeroSuppressesDiagnostic) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial $fatal(0, \"boom\");\n"
      "endmodule\n",
      f);
  EXPECT_EQ(run.out, "");
  EXPECT_TRUE(f.ctx.StopRequested());
  EXPECT_EQ(SeverityMessages(run.reports), "FATAL: boom\n");
}

TEST(SeveritySystemTaskSim, FatalWithoutFinishNumberDefaultsToLevelOne) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial $fatal;\n"
      "endmodule\n",
      f);
  EXPECT_EQ(run.out, "$finish at time 0\n");
  EXPECT_TRUE(f.ctx.StopRequested());
  EXPECT_EQ(SeverityMessages(run.reports), "FATAL\n");
}

TEST(SeveritySystemTaskSim, FatalFinishNumberFromParameterSelectsLevel) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  parameter int LVL = 2;\n"
      "  initial $fatal(LVL, \"boom\");\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  CaptureStdout();
  f.scheduler.Run();
  std::string out = GetCapturedStdout();
  EXPECT_EQ(out,
            "$finish at time 0\n"
            "$finish: memory and CPU time statistics unavailable\n");
  EXPECT_TRUE(f.ctx.StopRequested());
}

TEST(SeveritySystemTaskSim, WarningRendersMultipleFormatArguments) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  logic [7:0] a, b;\n"
                             "  initial begin\n"
                             "    a = 8'd5;\n"
                             "    b = 8'd7;\n"
                             "    $warning(\"a=%0d b=%0d\", a, b);\n"
                             "  end\n"
                             "endmodule\n"),
            "WARNING: a=5 b=7\n");
}

TEST(SeveritySystemTaskSim, MessageReportsHierarchicalScope) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial begin : blk\n"
      "    $info(\"hi\");\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_EQ(run.reports.size(), 1u);
  EXPECT_EQ(run.reports[0].severity, "INFO");
  EXPECT_EQ(run.reports[0].scope, "t.blk");
}

TEST(SeveritySystemTaskSim, MessageInATaskCalledFromANamedBlockNamesTheTask) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  task tk;\n"
      "    $error(\"x\");\n"
      "  endtask\n"
      "  initial begin : blk\n"
      "    tk;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_EQ(run.reports.size(), 1u);
  EXPECT_EQ(run.reports[0].severity, "ERROR");
  EXPECT_EQ(run.reports[0].scope, "t.tk");
}

TEST(SeveritySystemTaskSim, MessageReportsSourceLine) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial\n"
      "    $error(\"x\");\n"
      "endmodule\n",
      f);
  ASSERT_EQ(run.reports.size(), 1u);
  EXPECT_EQ(run.reports[0].severity, "ERROR");
  EXPECT_EQ(run.reports[0].line, 3u);
}

TEST(SeveritySystemTaskSim, AssertionDefaultFailActionIsError) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial assert (1'b0);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(SeverityMessages(run.reports), "ERROR: Assertion failed.\n");
  EXPECT_FALSE(f.ctx.StopRequested());
  EXPECT_TRUE(f.ctx.HasRuntimeErrors());
}

TEST(SeveritySystemTaskSim, InfoIncludesUserDefinedMessage) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial $info(\"hello world\");\n"
                             "endmodule\n"),
            "INFO: hello world\n");
}

void RunSeveritySource(SimFixture& f, const std::string& src) {
  auto* design = ElaborateSrc(src, f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
}

TEST(SeveritySystemTaskSim, ErrorRendersASformatfArgumentAsItsText) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  int v = 7;\n"
                             "  initial $error($sformatf(\"v is %0d\", v));\n"
                             "endmodule\n"),
            "ERROR: v is 7\n");
}

TEST(SeveritySystemTaskSim, InfoRendersABareArgumentInDecimal) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  int v = 5;\n"
                             "  initial $info(\"plain\", v);\n"
                             "endmodule\n"),
            "INFO: plain          5\n");
}

TEST(SeveritySystemTaskSim, ErrorLeavesTheRunWithARuntimeError) {
  SimFixture f;
  RunSeveritySource(f,
                    "module t;\n"
                    "  initial $error(\"e\");\n"
                    "endmodule\n");
  EXPECT_TRUE(f.ctx.HasRuntimeErrors());
}

TEST(SeveritySystemTaskSim, FatalLeavesTheRunWithARuntimeError) {
  SimFixture f;
  RunSeveritySource(f,
                    "module t;\n"
                    "  initial $fatal(0, \"f\");\n"
                    "endmodule\n");
  EXPECT_TRUE(f.ctx.HasRuntimeErrors());
}

TEST(SeveritySystemTaskSim, WarningLeavesTheRunWithNoRuntimeError) {
  SimFixture f;
  RunSeveritySource(f,
                    "module t;\n"
                    "  initial $warning(\"w\");\n"
                    "endmodule\n");
  EXPECT_FALSE(f.ctx.HasRuntimeErrors());
}

TEST(SeveritySystemTaskSim, MessageNamesTheFileAndLineOfTheCall) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  initial\n"
                       "    $info(\"here\");\n"
                       "endmodule\n",
                       f),
            "[0] INFO t (<test>:3): here\n");
}

struct ScopeRun {
  std::string reports;
  bool runtime_errors;
  bool stopped;
  uint64_t after;
};

ScopeRun RunAndRecord(const char* src, bool run_finals) {
  SimFixture f;
  ReportedRun run = RunReported(src, f, run_finals);
  auto* after = f.ctx.FindVariable("after");
  return {SeverityMessages(run.reports), f.ctx.HasRuntimeErrors(),
          f.ctx.StopRequested(),
          after != nullptr ? after->value.ToUint64() : 0};
}

constexpr std::pair<const char*, const char*> kFatalPlaces[] = {
    {"a task",
     "module t;\n"
     "  int after;\n"
     "  task tk();\n"
     "    $fatal(0, \"f\");\n"
     "  endtask\n"
     "  initial tk();\n"
     "  initial #5 after = 1;\n"
     "endmodule\n"},
    {"a function",
     "module t;\n"
     "  int after;\n"
     "  function int fn();\n"
     "    $fatal(0, \"f\");\n"
     "    return 1;\n"
     "  endfunction\n"
     "  int r;\n"
     "  initial r = fn();\n"
     "  initial #5 after = 1;\n"
     "endmodule\n"},
    {"a class method",
     "class C;\n"
     "  function void m();\n"
     "    $fatal(0, \"f\");\n"
     "  endfunction\n"
     "endclass\n"
     "module t;\n"
     "  int after;\n"
     "  C h = new;\n"
     "  initial h.m();\n"
     "  initial #5 after = 1;\n"
     "endmodule\n"},
    {"a program",
     "program t;\n"
     "  int after;\n"
     "  initial $fatal(0, \"f\");\n"
     "  initial #5 after = 1;\n"
     "endprogram\n"}};

TEST(SeveritySystemTaskSim, AFatalReachedFromEveryPlaceEndsTheRunWithAnError) {
  for (const auto& [kWhere, kSrc] : kFatalPlaces) {
    ScopeRun r = RunAndRecord(kSrc, false);
    EXPECT_EQ(r.reports, "FATAL: f\n") << kWhere;
    EXPECT_TRUE(r.runtime_errors) << kWhere;
    EXPECT_EQ(r.after, 0u) << kWhere;
  }
}

TEST(SeveritySystemTaskSim, AFatalInAFinalProcedureStopsTheRunWithAnError) {
  ScopeRun r = RunAndRecord(
      "module t;\n"
      "  final $fatal(0, \"f\");\n"
      "endmodule\n",
      true);
  EXPECT_EQ(r.reports, "FATAL: f\n");
  EXPECT_TRUE(r.stopped);
  EXPECT_TRUE(r.runtime_errors);
}

std::string RunCaptureBothStreams(const std::string& src) {
  std::ostringstream err;
  std::streambuf* old = std::cerr.rdbuf(err.rdbuf());
  SimFixture f;
  std::string out = RunCapture(src, f);
  std::cerr.rdbuf(old);
  return out + err.str();
}

constexpr std::pair<const char*, const char*> kWarningPlaces[] = {
    {"a task",
     "module t;\n"
     "  int after;\n"
     "  task tk();\n"
     "    $warning(\"w\");\n"
     "  endtask\n"
     "  initial begin\n"
     "    tk();\n"
     "    after = 1;\n"
     "  end\n"
     "endmodule\n"},
    {"a function",
     "module t;\n"
     "  int after;\n"
     "  function int fn();\n"
     "    $warning(\"w\");\n"
     "    return 1;\n"
     "  endfunction\n"
     "  initial begin\n"
     "    after = fn();\n"
     "  end\n"
     "endmodule\n"},
    {"a class method",
     "class C;\n"
     "  function void m();\n"
     "    $warning(\"w\");\n"
     "  endfunction\n"
     "endclass\n"
     "module t;\n"
     "  int after;\n"
     "  C h = new;\n"
     "  initial begin\n"
     "    h.m();\n"
     "    after = 1;\n"
     "  end\n"
     "endmodule\n"},
    {"a program",
     "program t;\n"
     "  int after;\n"
     "  initial begin\n"
     "    $warning(\"w\");\n"
     "    after = 1;\n"
     "  end\n"
     "endprogram\n"}};

TEST(SeveritySystemTaskSim,
     AWarningFromEveryPlaceLetsTheRunContinueWithoutAnError) {
  for (const auto& [kWhere, kSrc] : kWarningPlaces) {
    ScopeRun r = RunAndRecord(kSrc, false);
    EXPECT_EQ(r.reports, "WARNING: w\n") << kWhere;
    EXPECT_FALSE(r.runtime_errors) << kWhere;
    EXPECT_EQ(r.after, 1u) << kWhere;
  }
}

constexpr std::pair<const char*, const char*> kErrorPlaces[] = {
    {"a task",
     "module t;\n"
     "  int after;\n"
     "  task tk();\n"
     "    $error(\"e\");\n"
     "  endtask\n"
     "  initial begin\n"
     "    tk();\n"
     "    after = 1;\n"
     "  end\n"
     "endmodule\n"},
    {"a function",
     "module t;\n"
     "  int after;\n"
     "  function int fn();\n"
     "    $error(\"e\");\n"
     "    return 1;\n"
     "  endfunction\n"
     "  initial begin\n"
     "    after = fn();\n"
     "  end\n"
     "endmodule\n"},
    {"a class method",
     "class C;\n"
     "  function void m();\n"
     "    $error(\"e\");\n"
     "  endfunction\n"
     "endclass\n"
     "module t;\n"
     "  int after;\n"
     "  C h = new;\n"
     "  initial begin\n"
     "    h.m();\n"
     "    after = 1;\n"
     "  end\n"
     "endmodule\n"},
    {"a program",
     "program t;\n"
     "  int after;\n"
     "  initial begin\n"
     "    $error(\"e\");\n"
     "    after = 1;\n"
     "  end\n"
     "endprogram\n"},
    {"a final procedure",
     "module t;\n"
     "  int after;\n"
     "  final begin\n"
     "    $error(\"e\");\n"
     "    after = 1;\n"
     "  end\n"
     "endmodule\n"}};

TEST(SeveritySystemTaskSim,
     AnErrorFromEveryPlaceRecordsAnErrorAndTheRunContinues) {
  for (const auto& [kWhere, kSrc] : kErrorPlaces) {
    ScopeRun r = RunAndRecord(kSrc, true);
    EXPECT_EQ(r.reports, "ERROR: e\n") << kWhere;
    EXPECT_TRUE(r.runtime_errors) << kWhere;
    EXPECT_FALSE(r.stopped) << kWhere;
    EXPECT_EQ(r.after, 1u) << kWhere;
  }
}

TEST(SeveritySystemTaskSim, InfoLeavesTheRunWithNoRuntimeError) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial $info(\"i\");\n"
      "endmodule\n",
      f);
  EXPECT_EQ(SeverityMessages(run.reports), "INFO: i\n");
  EXPECT_FALSE(f.ctx.HasRuntimeErrors());
  EXPECT_FALSE(f.ctx.StopRequested());
}

TEST(SeveritySystemTaskSim, EveryPrintedMessageNamesItsSeverity) {
  EXPECT_EQ(RunCaptureBothStreams("module t;\n"
                                  "  initial begin\n"
                                  "    $warning(\"w\");\n"
                                  "    $error(\"e\");\n"
                                  "    $fatal(0, \"f\");\n"
                                  "  end\n"
                                  "endmodule\n"),
            "[0] WARNING t (<test>:3): w\n"
            "[0] ERROR t (<test>:4): e\n"
            "[0] FATAL t (<test>:5): f\n");
}

TEST(SeveritySystemTaskSim, AFatalMessageIsFormattedAsDisplayFormatsIt) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  int v = 7;\n"
                             "  initial $fatal(1, \"v=%0d w=%h\", v, 8'hA5);\n"
                             "endmodule\n"),
            "FATAL: v=7 w=a5\n");
}

TEST(SeveritySystemTaskSim, AMessageWithoutUserTextIsTheHeaderAlone) {
  EXPECT_EQ(RunCaptureBothStreams("module t;\n"
                                  "  initial begin\n"
                                  "    $info;\n"
                                  "    $warning();\n"
                                  "    $error;\n"
                                  "    $fatal(0);\n"
                                  "  end\n"
                                  "endmodule\n"),
            "[0] INFO t (<test>:3)\n"
            "[0] WARNING t (<test>:4)\n"
            "[0] ERROR t (<test>:5)\n"
            "[0] FATAL t (<test>:6)\n");
}

std::string ScopeOf(const std::string& src) {
  SimFixture f;
  ReportedRun run = RunReported(src, f);
  return run.reports.empty() ? std::string() : run.reports.back().scope;
}

TEST(SeveritySystemTaskSim, AMessageNamesTheInstancePathOfANonTopInstance) {
  EXPECT_EQ(ScopeOf("module sub;\n"
                    "  initial $info(\"i\");\n"
                    "endmodule\n"
                    "module t;\n"
                    "  sub u();\n"
                    "endmodule\n"),
            "t.u");
  EXPECT_EQ(ScopeOf("module sub;\n"
                    "  initial begin : b\n"
                    "    $info(\"i\");\n"
                    "  end\n"
                    "endmodule\n"
                    "module t;\n"
                    "  sub u();\n"
                    "endmodule\n"),
            "t.u.b");
}

TEST(SeveritySystemTaskSim, AMessageNamesTheTaskOrFunctionItIsCalledIn) {
  EXPECT_EQ(ScopeOf("module t;\n"
                    "  task tk();\n"
                    "    $info(\"i\");\n"
                    "  endtask\n"
                    "  initial tk();\n"
                    "endmodule\n"),
            "t.tk");
  EXPECT_EQ(ScopeOf("module t;\n"
                    "  function int fn();\n"
                    "    $info(\"i\");\n"
                    "    return 1;\n"
                    "  endfunction\n"
                    "  int r;\n"
                    "  initial r = fn();\n"
                    "endmodule\n"),
            "t.fn");
}

TEST(SeveritySystemTaskSim,
     AMessageInAModuleTaskCalledFromAGenerateBlockNamesTheTask) {
  EXPECT_EQ(ScopeOf("module t;\n"
                    "  task tk();\n"
                    "    $info(\"i\");\n"
                    "  endtask\n"
                    "  if (1) begin : g\n"
                    "    initial tk();\n"
                    "  end\n"
                    "endmodule\n"),
            "t.tk");
}

TEST(SeveritySystemTaskSim, AMessageFromAClassMethodNamesTheMethod) {
  EXPECT_EQ(ScopeOf("class C;\n"
                    "  function void m();\n"
                    "    $info(\"i\");\n"
                    "  endfunction\n"
                    "endclass\n"
                    "module t;\n"
                    "  C h = new;\n"
                    "  initial h.m();\n"
                    "endmodule\n"),
            "$unit::C::m");
  EXPECT_EQ(ScopeOf("module t;\n"
                    "  class C;\n"
                    "    static task m();\n"
                    "      $info(\"i\");\n"
                    "    endtask\n"
                    "  endclass\n"
                    "  initial C::m();\n"
                    "endmodule\n"),
            "t.C::m");
}

TEST(SeveritySystemTaskSim, AMessageFromAPackageOrUnitSubroutineNamesItsScope) {
  EXPECT_EQ(ScopeOf("package pkg;\n"
                    "  function void pf();\n"
                    "    $info(\"i\");\n"
                    "  endfunction\n"
                    "endpackage\n"
                    "module t;\n"
                    "  initial pkg::pf();\n"
                    "endmodule\n"),
            "pkg::pf");
  EXPECT_EQ(ScopeOf("task ut();\n"
                    "  $info(\"i\");\n"
                    "endtask\n"
                    "module t;\n"
                    "  initial ut();\n"
                    "endmodule\n"),
            "$unit::ut");
}

TEST(SeveritySystemTaskSim, AMessageNamesThePathThroughAGenerateBlock) {
  EXPECT_EQ(ScopeOf("module t;\n"
                    "  if (1) begin : g\n"
                    "    initial $info(\"i\");\n"
                    "  end\n"
                    "endmodule\n"),
            "t.g");
  EXPECT_EQ(ScopeOf("module t;\n"
                    "  for (genvar i = 0; i < 1; i++) begin : g\n"
                    "    initial $info(\"i\");\n"
                    "  end\n"
                    "endmodule\n"),
            "t.g[0]");
}

}  // namespace
