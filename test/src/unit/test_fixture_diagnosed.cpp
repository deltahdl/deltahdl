#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kSource =
    "module m;\n"
    "  logic x\n"
    "endmodule\n";

struct Engine {
  SourceManager mgr;
  uint32_t file_id = mgr.AddFile("<test>", kSource);
  ReadTrackedDiagEngine diag{mgr};

  void ReportError(const char* message = "expected ';'", uint32_t line = 3) {
    diag.Engine().Error(SourceLoc{file_id, line, 1}, message,
                        Subclause::None());
  }
};

constexpr const char* kUnreadReport =
    "the source drew an error the case never read";

void HandOverAnErrorNobodyReads() {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  outcome.Record(kSource);
}

TEST(Diagnosed, AnErrorHandedOverAndNeverReadFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(HandOverAnErrorNobodyReads(), kUnreadReport);
}

TEST(Diagnosed, TheReportNamesTheSourceAndTheErrorItDrew) {
  EXPECT_NONFATAL_FAILURE(HandOverAnErrorNobodyReads(), "  logic x\n");
  EXPECT_NONFATAL_FAILURE(HandOverAnErrorNobodyReads(), "line 3: expected ';'");
}

TEST(Diagnosed, ReadingTheAnswerAfterTheHandoverDischargesIt) {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  outcome.Record(kSource);

  EXPECT_TRUE(outcome);
}

void HandOverThenQuery(void (*read)(const ReadTrackedDiagEngine&)) {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  outcome.Record(kSource);
  read(e.diag);
}

TEST(Diagnosed, AskingForTheErrorsAfterTheHandoverDischargesIt) {
  HandOverThenQuery(
      [](const ReadTrackedDiagEngine& d) { static_cast<void>(d.HasErrors()); });
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    static_cast<void>(d.ErrorCount());
  });
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    static_cast<void>(d.Diagnostics().size());
  });
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    static_cast<void>(d.Diagnostics().empty());
  });
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    static_cast<void>(d.Diagnostics().ErrorCount());
  });
}

TEST(Diagnosed, NamingAReportByItsPlaceDischargesIt) {
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    EXPECT_EQ(d.Diagnostics()[0].message, "expected ';'");
  });
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    EXPECT_EQ(d.Diagnostics().First().message, "expected ';'");
  });
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    EXPECT_EQ(d.Diagnostics().Last().message, "expected ';'");
  });
}

void LetDeltahdlReadTheErrors() {
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    const DiagEngine& own = d;
    static_cast<void>(own.HasErrors());
    static_cast<void>(own.ErrorCount());
    static_cast<void>(own.Diagnostics().size());
  });
}

TEST(Diagnosed, AReadThroughTheEngineDeltahdlHoldsDoesNotDischargeIt) {
  EXPECT_NONFATAL_FAILURE(LetDeltahdlReadTheErrors(), kUnreadReport);
}

void CheckThatAnotherMessageIsAbsent() {
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    EXPECT_EQ(FindMessage(d.Diagnostics(), "duplicate declaration"), nullptr);
    EXPECT_FALSE(ReportedError(d.Diagnostics(), "expected ';'", 2, ""));
    EXPECT_FALSE(ErrorOnLine(d.Diagnostics(), 2));
  });
}

TEST(Diagnosed, AnAbsentMessageDoesNotDischargeAnotherError) {
  EXPECT_NONFATAL_FAILURE(CheckThatAnotherMessageIsAbsent(),
                          "line 3: expected ';'");
}

void LoopOverTheReports() {
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    for (const Diagnostic& report : d.Diagnostics()) {
      EXPECT_NE(report.message, "duplicate declaration");
    }
  });
}

TEST(Diagnosed, ALoopOverTheReportsDoesNotDischargeThem) {
  EXPECT_NONFATAL_FAILURE(LoopOverTheReports(), kUnreadReport);
}

TEST(Diagnosed, MatchingTheErrorsMessageDischargesIt) {
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    EXPECT_NE(FindMessage(d.Diagnostics(), "expected"), nullptr);
  });
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    EXPECT_TRUE(ReportedError(d.Diagnostics(), "expected ';'", 3, ""));
  });
  HandOverThenQuery([](const ReadTrackedDiagEngine& d) {
    EXPECT_TRUE(ErrorOnLine(d.Diagnostics(), 3));
  });
}

void MatchOneErrorOfTwo(void (*then)(const DiagnosticView&),
                        uint32_t other_line = 1) {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  e.ReportError("unexpected token", other_line);
  outcome.Record(kSource);

  EXPECT_NE(FindMessage(e.diag.Diagnostics(), "expected ';'"), nullptr);
  then(e.diag.Diagnostics());
}

bool ReportsMissingSemicolonOn(const DiagnosticView& diags, uint32_t line) {
  return static_cast<bool>(ReportedError(diags, "expected ';'", line, ""));
}

void FindNoErrorOnLineTwo(const DiagnosticView& diags) {
  EXPECT_FALSE(ErrorOnLine(diags, 2));
}

void FindNoMissingParenthesis(const DiagnosticView& diags) {
  EXPECT_FALSE(ReportedError(diags, "expected ')'", 2, ""));
}

void FindNoMissingParenthesisOnLineThree(const DiagnosticView& diags) {
  EXPECT_FALSE(ReportedError(diags, "expected ')'", 3, ""));
}

void FindNoMissingSemicolonOnLineOne(const DiagnosticView& diags) {
  EXPECT_FALSE(ReportsMissingSemicolonOn(diags, 1));
}

void FindNoMissingSemicolonOnLineTwo(const DiagnosticView& diags) {
  EXPECT_FALSE(ReportsMissingSemicolonOn(diags, 2));
}

void LoopOverEveryReport(const DiagnosticView& diags) {
  for (const Diagnostic& diag : diags) EXPECT_NE(diag.loc.line, 2u);
}

void TakeThePlainVector(const DiagnosticView& diags) {
  const std::vector<Diagnostic>& all = diags;
  EXPECT_NE(&all, nullptr);
}

TEST(Diagnosed, ACaseThatOnlyMatchesErrorsNeedsOneOfItsSource) {
  MatchOneErrorOfTwo([](const DiagnosticView&) {});
}

TEST(Diagnosed, ASearchInVainHoldsTheCaseToEveryError) {
  EXPECT_NONFATAL_FAILURE(MatchOneErrorOfTwo(FindNoErrorOnLineTwo),
                          kUnreadReport);
  EXPECT_NONFATAL_FAILURE(MatchOneErrorOfTwo(FindNoErrorOnLineTwo),
                          "  line 1: unexpected token\n");
  EXPECT_NONFATAL_FAILURE(MatchOneErrorOfTwo(FindNoMissingParenthesis),
                          "  line 1: unexpected token\n");
  EXPECT_NONFATAL_FAILURE(MatchOneErrorOfTwo(LoopOverEveryReport),
                          "  line 1: unexpected token\n");
  EXPECT_NONFATAL_FAILURE(MatchOneErrorOfTwo(TakeThePlainVector),
                          "  line 1: unexpected token\n");
}

TEST(Diagnosed, AReportFoundElsewhereAnswersForItsAbsenceOnALine) {
  MatchOneErrorOfTwo(FindNoMissingSemicolonOnLineTwo);
}

TEST(Diagnosed, AnErrorOnTheSearchedLineIsStillToBeRead) {
  EXPECT_NONFATAL_FAILURE(MatchOneErrorOfTwo(FindNoMissingSemicolonOnLineOne),
                          "  line 1: unexpected token\n");
}

TEST(Diagnosed, AnErrorBesideAMatchedOneIsKnownToTheCase) {
  MatchOneErrorOfTwo(FindNoErrorOnLineTwo, 3);
  MatchOneErrorOfTwo(FindNoMissingParenthesis, 3);
  MatchOneErrorOfTwo(LoopOverEveryReport, 3);
}

TEST(Diagnosed, AnErrorBesideAMatchedOneIsReadWhenItsLineWasSearchedInVain) {
  EXPECT_NONFATAL_FAILURE(
      MatchOneErrorOfTwo(FindNoMissingParenthesisOnLineThree, 3),
      "  line 3: unexpected token\n");
}

void FindTheReportInOneSourceAndMissItInAnother() {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  outcome.Record(kSource);
  e.ReportError("unexpected token", 1);
  e.ReportError("unknown module 'n'");
  outcome.Record("module second; endmodule\n");

  EXPECT_TRUE(ReportsMissingSemicolonOn(e.diag.Diagnostics(), 3));
  EXPECT_NE(FindMessage(e.diag.Diagnostics(), "unknown module"), nullptr);
  EXPECT_FALSE(ReportsMissingSemicolonOn(e.diag.Diagnostics(), 2));
}

TEST(Diagnosed, AReportFoundInOneSourceDoesNotAnswerForAnother) {
  EXPECT_NONFATAL_FAILURE(FindTheReportInOneSourceAndMissItInAnother(),
                          "  line 1: unexpected token\n");
}

void MatchOnlyTheFirstSourcesError() {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  outcome.Record(kSource);
  e.ReportError("unexpected token");
  outcome.Record("module second; endmodule\n");

  EXPECT_NE(FindMessage(e.diag.Diagnostics(), "expected ';'"), nullptr);
}

TEST(Diagnosed, AMatchInOneSourceDoesNotAccountForAnothersErrors) {
  EXPECT_NONFATAL_FAILURE(MatchOnlyTheFirstSourcesError(),
                          "  line 3: unexpected token\n"
                          "module second; endmodule\n");
}

void QueryThenHandOver() {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  static_cast<void>(e.diag.HasErrors());
  outcome.Record(kSource);
}

TEST(Diagnosed, AQueryBeforeTheHandoverDoesNotDischargeIt) {
  EXPECT_NONFATAL_FAILURE(QueryThenHandOver(), kUnreadReport);
}

TEST(Diagnosed, ASecondHandoverLeavesTheFirstSourcesMatchedErrorRead) {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  outcome.Record(kSource);
  EXPECT_NE(FindMessage(e.diag.Diagnostics(), "expected ';'"), nullptr);

  outcome.Record("module second; endmodule\n");
}

void ReportAnErrorNobodyQueries() {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
}

TEST(Diagnosed, AnErrorNoQueryFollowsFailsTheCaseWithoutAHandover) {
  EXPECT_NONFATAL_FAILURE(ReportAnErrorNobodyQueries(), kUnreadReport);
}

TEST(Diagnosed, AnErrorAQueryFollowsDischargesItWithoutAHandover) {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();

  static_cast<void>(e.diag.ErrorCount());
}

void ReportAnErrorAfterAReadHandover() {
  Engine e;
  Diagnosed outcome{e.diag};
  outcome.Record(kSource);
  EXPECT_FALSE(outcome);
  e.ReportError();
}

TEST(Diagnosed, AnErrorReportedAfterTheHandoverAndNeverReadFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(ReportAnErrorAfterAReadHandover(), kUnreadReport);
}

TEST(Diagnosed, AnAcceptedSourceNeverReadRaisesNothing) {
  Engine e;
  Diagnosed outcome{e.diag};
  outcome.Record(kSource);
}

TEST(Diagnosed, AWarningNeverReadRaisesNothing) {
  Engine e;
  Diagnosed outcome{e.diag};
  e.diag.Engine().Warning(SourceLoc{e.file_id, 1, 1}, "module has no ports",
                          Subclause::None());
  outcome.Record(kSource);
}

TEST(Diagnosed, AnExcusedHandoverRaisesNothing) {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  outcome.Record(kSource);

  outcome.Excuse();
}

void MoveAnUnreadHandover() {
  Engine e;
  Diagnosed first{e.diag};
  e.ReportError();
  first.Record(kSource);
  Diagnosed second(std::move(first));
}

TEST(Diagnosed, AMoveCarriesTheObligationAndRaisesItOnce) {
  EXPECT_NONFATAL_FAILURE(MoveAnUnreadHandover(), kUnreadReport);
}

void AssignAnAnswerNobodyReads() {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  outcome = e.diag.HasErrors();
}

TEST(Diagnosed, AnAssignedAnswerIsAHandoverOfItsOwn) {
  EXPECT_NONFATAL_FAILURE(AssignAnAnswerNobodyReads(), kUnreadReport);
}

std::size_t UnreadIn(const Engine& e) {
  return e.diag.Diagnostics().UnreadErrors().size();
}

TEST(ReadTrackedDiagEngine, AnErrorIsUnreadUntilTheErrorsAreAskedFor) {
  Engine e;
  e.ReportError();
  EXPECT_EQ(UnreadIn(e), 1u);

  static_cast<void>(e.diag.HasErrors());

  EXPECT_EQ(UnreadIn(e), 0u);
}

TEST(ReadTrackedDiagEngine, AQueryBeforeAnErrorDoesNotReadIt) {
  Engine e;
  EXPECT_FALSE(e.diag.HasErrors());
  e.ReportError();

  EXPECT_EQ(UnreadIn(e), 1u);
}

TEST(ReadTrackedDiagEngine, AnErrorAfterTheLastQueryIsUnreadAgain) {
  Engine e;
  e.ReportError();
  static_cast<void>(e.diag.HasErrors());
  e.ReportError("unexpected token in module body");

  ASSERT_EQ(UnreadIn(e), 1u);
  EXPECT_EQ(e.diag.Diagnostics().UnreadErrors()[0]->message,
            "unexpected token in module body");
}

TEST(ReadTrackedDiagEngine, AWarningLeavesNoErrorUnread) {
  Engine e;
  e.diag.Engine().Warning(SourceLoc{e.file_id, 1, 1}, "module has no ports",
                          Subclause::None());

  EXPECT_EQ(UnreadIn(e), 0u);
}

TEST(ReadTrackedDiagEngine, AWarningPromotedToAnErrorIsUnread) {
  Engine e;
  e.diag.Engine().SetWarningsAsErrors(true);
  e.diag.Engine().Warning(SourceLoc{e.file_id, 1, 1}, "module has no ports",
                          Subclause::None());

  EXPECT_EQ(UnreadIn(e), 1u);
}

TEST(ReadTrackedDiagEngine, ASuppressedErrorLeavesNoErrorUnread) {
  Engine e;
  e.diag.Engine().PushSuppress();
  e.ReportError();
  e.diag.Engine().PopSuppress();

  EXPECT_EQ(UnreadIn(e), 0u);
}

TEST(ReadTrackedDiagEngine, AskingWhichErrorsAreUnreadIsNotItselfARead) {
  Engine e;
  e.ReportError();

  EXPECT_EQ(UnreadIn(e), 1u);
  EXPECT_EQ(UnreadIn(e), 1u);
  static_cast<void>(e.diag.HasErrors());
}

void HandReportsToACaseThatReadsNone() {
  Engine e;
  e.ReportError();
  HandedOverDiagnostics reports(e.diag, kSource);
}

TEST(HandedOverDiagnostics, AnErrorTheCaseNeverReadsFailsIt) {
  EXPECT_NONFATAL_FAILURE(HandReportsToACaseThatReadsNone(), kUnreadReport);
  EXPECT_NONFATAL_FAILURE(HandReportsToACaseThatReadsNone(), "  logic x\n");
}

TEST(HandedOverDiagnostics, TheCaseAnswersForTheErrorsInPlaceOfTheEngine) {
  Engine e;
  Diagnosed outcome{e.diag};
  e.ReportError();
  outcome.Record(kSource);
  HandedOverDiagnostics reports(e.diag, kSource);

  EXPECT_NE(FindMessage(reports, "expected ';'"), nullptr);
}

struct GuardedRun {
  SourceManager mgr;
  uint32_t first = mgr.AddFile("<first>", "module first; endmodule\n");
  uint32_t second = mgr.AddFile("<second>", kSource);
  GuardedDiagEngine diag{mgr};

  explicit GuardedRun(void (*then)(const GuardedRun&) = nullptr) {
    diag.Engine().Error(SourceLoc{second, 3, 1}, "expected ';'",
                        Subclause::None());
    if (then != nullptr) then(*this);
  }
};

TEST(GuardedDiagEngine, AnErrorNobodyReadFailsTheCaseWhereTheEngineEnds) {
  EXPECT_NONFATAL_FAILURE(GuardedRun{}, kUnreadReport);
  EXPECT_NONFATAL_FAILURE(GuardedRun{}, "line 3: expected ';'");
}

TEST(GuardedDiagEngine, TheReportShowsTheFileTheErrorStandsIn) {
  EXPECT_NONFATAL_FAILURE(GuardedRun{}, kSource);
}

TEST(GuardedDiagEngine, AnErrorTheCaseReadsRaisesNothing) {
  const GuardedRun kAsked{
      [](const GuardedRun& run) { static_cast<void>(run.diag.HasErrors()); }};
  const GuardedRun kMatched{[](const GuardedRun& run) {
    EXPECT_TRUE(ReportedError(run.diag.Diagnostics(), "expected ';'", 3, ""));
  }};
}

TEST(GuardedDiagEngine, AReadOfTheSameReportsElsewhereReadsItsOwn) {
  const GuardedRun kRun{[](const GuardedRun& run) {
    const std::vector<Diagnostic> kCopy = run.diag.Engine().Diagnostics();
    EXPECT_NE(FindMessage(run.diag.ViewOf(kCopy), "expected ';'"), nullptr);
  }};
}

TEST(GuardedDiagEngine, AWarningNobodyReadRaisesNothing) {
  SourceManager mgr;
  const uint32_t kFile = mgr.AddFile("<test>", kSource);
  GuardedDiagEngine diag{mgr};
  diag.Engine().Warning(SourceLoc{kFile, 1, 1}, "module has no ports",
                        Subclause::None());
}

}  // namespace
