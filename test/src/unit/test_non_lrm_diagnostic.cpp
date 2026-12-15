#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <streambuf>
#include <string>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"

using namespace delta;

namespace {

struct EngineFixture {
  SourceManager mgr;
  uint32_t file_id = mgr.AddFile("cell.sv",
                                 "module one_cell;\n"
                                 "endmodule\n");
  GuardedDiagEngine diag{mgr};

  SourceLoc Loc(uint32_t line, uint32_t column) const {
    return SourceLoc{file_id, line, column};
  }
};

TEST(Diagnostics, ErrorIsRecordedWithItsMessage) {
  EngineFixture f;
  f.diag.Engine().Error(f.Loc(2, 4), "two libraries claim this description",
                        Subclause::None());

  ASSERT_EQ(f.diag.Diagnostics().size(), 1u);
  EXPECT_EQ(f.diag.Diagnostics().First().message,
            "two libraries claim this description");
  EXPECT_EQ(f.diag.Diagnostics().First().loc.line, 2u);
  EXPECT_EQ(f.diag.Diagnostics().First().loc.column, 4u);
}

TEST(Diagnostics, ErrorIsRecordedWithItsSeverity) {
  EngineFixture f;
  f.diag.Engine().Warning(f.Loc(1, 8),
                          "cell name collides with one already written",
                          Subclause::None());
  f.diag.Engine().Error(f.Loc(2, 4), "two libraries claim this description",
                        Subclause::None());

  ASSERT_EQ(f.diag.Diagnostics().size(), 2u);
  EXPECT_EQ(f.diag.Diagnostics().Last().severity, DiagSeverity::kError);
  EXPECT_NE(f.diag.Diagnostics().First().severity,
            f.diag.Diagnostics().Last().severity);
}

TEST(Diagnostics, WarningIsRecordedWithItsSeverity) {
  EngineFixture f;
  f.diag.Engine().Warning(f.Loc(1, 8),
                          "cell name collides with one already written",
                          Subclause::None());

  ASSERT_EQ(f.diag.Diagnostics().size(), 1u);
  EXPECT_EQ(f.diag.Diagnostics().First().severity, DiagSeverity::kWarning);
}

bool IsDeclaredSeverity(DiagSeverity sev) {
  switch (sev) {
    case DiagSeverity::kWarning:
    case DiagSeverity::kError:
      return true;
  }
  return false;
}

TEST(Diagnostics, EverySeverityHasAProducer) {
  EngineFixture f;
  f.diag.Engine().Warning(f.Loc(1, 8),
                          "cell name collides with one already written",
                          Subclause::None());
  f.diag.Engine().Error(f.Loc(2, 4), "two libraries claim this description",
                        Subclause::None());

  ASSERT_EQ(f.diag.Diagnostics().size(), 2u);
  std::set<DiagSeverity> produced;
  for (const auto& d : f.diag.Diagnostics()) {
    produced.insert(d.severity);
  }

  std::set<DiagSeverity> declared;
  for (uint32_t raw = 0; raw <= 0xff; ++raw) {
    auto sev = static_cast<DiagSeverity>(static_cast<uint8_t>(raw));
    if (IsDeclaredSeverity(sev)) {
      declared.insert(sev);
    }
  }

  EXPECT_EQ(produced, declared);
}

TEST(Diagnostics, RecordsAreReturnedInTheOrderTheyWereReported) {
  EngineFixture f;
  f.diag.Engine().Error(f.Loc(1, 8), "cannot read source description: absent.v",
                        Subclause::None());
  f.diag.Engine().Error(f.Loc(2, 4), "unexpected token in module body",
                        Subclause::None());

  ASSERT_EQ(f.diag.Diagnostics().size(), 2u);
  EXPECT_EQ(f.diag.Diagnostics().First().message,
            "cannot read source description: absent.v");
  EXPECT_EQ(f.diag.Diagnostics().Last().message,
            "unexpected token in module body");
}

TEST(Diagnostics, SuppressedDiagnosticIsNotRecorded) {
  EngineFixture f;
  f.diag.Engine().Error(f.Loc(1, 8), "cannot read source description: absent.v",
                        Subclause::None());
  f.diag.Engine().PushSuppress();
  f.diag.Engine().Error(f.Loc(2, 4), "unexpected token in module body",
                        Subclause::None());
  f.diag.Engine().PopSuppress();

  ASSERT_EQ(f.diag.Diagnostics().size(), 1u);
  EXPECT_EQ(f.diag.Diagnostics().First().message,
            "cannot read source description: absent.v");
}

TEST(Diagnostics, SuppressedWarningIsNotCountedAsASuppressedError) {
  EngineFixture f;
  f.diag.Engine().PushSuppress();
  f.diag.Engine().Warning(f.Loc(1, 8),
                          "cell name collides with one already written",
                          Subclause::None());
  EXPECT_EQ(f.diag.Engine().SuppressedErrorCount(), 0u);
  f.diag.Engine().Error(f.Loc(2, 4), "unexpected token in module body",
                        Subclause::None());
  f.diag.Engine().PopSuppress();

  EXPECT_EQ(f.diag.Engine().SuppressedErrorCount(), 1u);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(Diagnostics, ReportWithoutAColumnQuotesItsLineWithoutACaret) {
  EngineFixture f;
  std::ostringstream captured;
  std::streambuf* old_buf = std::cerr.rdbuf(captured.rdbuf());
  f.diag.Engine().Error(f.Loc(2, 0), "two libraries claim this description",
                        Subclause::None());
  std::cerr.rdbuf(old_buf);
  EXPECT_EQ(f.diag.ErrorCount(), 1u);

  EXPECT_NE(captured.str().find("  endmodule\n"), std::string::npos);
  EXPECT_EQ(captured.str().find('^'), std::string::npos);
}

TEST(Diagnostics, SubclauseNamedInTheReportIsRecorded) {
  EngineFixture f;
  f.diag.Engine().Error(f.Loc(2, 4), "two libraries claim this description",
                        Subclause("11.4.14"));

  ASSERT_EQ(f.diag.Diagnostics().size(), 1u);
  EXPECT_EQ(f.diag.Diagnostics().First().subclause, "11.4.14");
}

TEST(Diagnostics, SubclauseReportedWithAWarningIsRecorded) {
  EngineFixture f;
  f.diag.Engine().Warning(f.Loc(1, 8),
                          "cell name collides with one already written",
                          Subclause("16.12.17"));

  ASSERT_EQ(f.diag.Diagnostics().size(), 1u);
  EXPECT_EQ(f.diag.Diagnostics().First().subclause, "16.12.17");
}

TEST(Diagnostics, ReportStatingNoRuleOfTheStandardCarriesAnEmptySubclause) {
  EngineFixture f;
  f.diag.Engine().Error(f.Loc(2, 4), "two libraries claim this description",
                        Subclause("11.4.14"));
  f.diag.Engine().Error(f.Loc(1, 8), "cannot read source description: absent.v",
                        Subclause::None());

  ASSERT_EQ(f.diag.Diagnostics().size(), 2u);
  EXPECT_EQ(f.diag.Diagnostics().Last().subclause, "");
}

TEST(Diagnostics, SubclauseIsPrintedWithTheMessage) {
  EngineFixture f;
  std::ostringstream captured;
  std::streambuf* old_buf = std::cerr.rdbuf(captured.rdbuf());
  f.diag.Engine().Error(f.Loc(2, 4), "two libraries claim this description",
                        Subclause("11.4.14"));
  std::cerr.rdbuf(old_buf);
  EXPECT_EQ(f.diag.ErrorCount(), 1u);

  EXPECT_NE(captured.str().find("two libraries claim this description"),
            std::string::npos);
  EXPECT_NE(captured.str().find("(§11.4.14)"), std::string::npos);
}

size_t CountOccurrences(const std::string& haystack,
                        const std::string& needle) {
  size_t count = 0;
  for (size_t at = haystack.find(needle); at != std::string::npos;
       at = haystack.find(needle, at + needle.size())) {
    ++count;
  }
  return count;
}

TEST(Diagnostics, SubclauseIsPrintedExactlyOnce) {
  EngineFixture f;
  std::ostringstream captured;
  std::streambuf* old_buf = std::cerr.rdbuf(captured.rdbuf());
  f.diag.Engine().Error(f.Loc(2, 4), "two libraries claim this description",
                        Subclause("11.4.14"));
  std::cerr.rdbuf(old_buf);
  EXPECT_EQ(f.diag.ErrorCount(), 1u);

  EXPECT_EQ(CountOccurrences(captured.str(), "(§"), 1u);
}

TEST(Diagnostics, SuppressedDiagnosticWithASubclauseIsNotRecorded) {
  EngineFixture f;
  f.diag.Engine().PushSuppress();
  f.diag.Engine().Error(f.Loc(2, 4), "two libraries claim this description",
                        Subclause("11.4.14"));
  f.diag.Engine().PopSuppress();

  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(Diagnostics, WarningPromotedToAnErrorIsRecordedAsAnError) {
  EngineFixture f;
  f.diag.Engine().SetWarningsAsErrors(true);
  f.diag.Engine().Warning(f.Loc(1, 8),
                          "cell name collides with one already written",
                          Subclause::None());

  ASSERT_EQ(f.diag.Diagnostics().size(), 1u);
  EXPECT_EQ(f.diag.Diagnostics().First().severity, DiagSeverity::kError);
}

TEST(Diagnostics, EveryReportedLocationIsValid) {
  EngineFixture f;
  f.diag.Engine().Error(f.Loc(1, 8),
                        "reference through a null virtual interface",
                        Subclause("25.9"));
  f.diag.Engine().Warning(f.Loc(2, 3), "bounded queue overflow in push_back",
                          Subclause("7.10.1"));

  ASSERT_EQ(f.diag.Diagnostics().size(), 2u);
  for (const auto& d : f.diag.Diagnostics()) {
    EXPECT_TRUE(d.loc.IsValid()) << d.message;
  }
}

}  // namespace
