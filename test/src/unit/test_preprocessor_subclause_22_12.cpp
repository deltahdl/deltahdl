#include <gtest/gtest.h>

#include <string>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "fixture_preprocessor.h"
#include "helpers_preprocess_and_parse_under_path.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

TEST(Preprocessor, Line_OverridesLineNumber) {
  PreprocFixture f;
  auto out = Preprocess("`line 42 \"foo.sv\" 0\nat `__LINE__\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at 42"), std::string::npos) << out;
}

TEST(Preprocessor, Line_OverridesFileName) {
  PreprocFixture f;
  auto out = Preprocess("`line 10 \"original.sv\" 0\nat `__FILE__\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at \"original.sv\""), std::string::npos) << out;
}

TEST(Preprocessor, Line_FullPathFilename) {
  PreprocFixture f;
  auto out =
      Preprocess("`line 1 \"/home/user/src/design.sv\" 0\nat `__FILE__\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at \"/home/user/src/design.sv\""), std::string::npos)
      << out;
}

TEST(Preprocessor, Line_RelativePathFilename) {
  PreprocFixture f;
  auto out = Preprocess("`line 5 \"../lib/pkg.sv\" 1\nat `__FILE__\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at \"../lib/pkg.sv\""), std::string::npos) << out;
}

TEST(Preprocessor, Line_Level0_NoError) {
  PreprocFixture f;
  Preprocess("`line 1 \"test.sv\" 0\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Line_Level1_IncludeEnter) {
  PreprocFixture f;
  Preprocess("`line 1 \"included.sv\" 1\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Line_Level2_IncludeExit) {
  PreprocFixture f;
  Preprocess("`line 3 \"orig.v\" 2\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Line_IllegalLevel) {
  PreprocFixture f;
  Preprocess("`line 1 \"somefile\" 3\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`line level must be 0, 1, or 2", 1, "22.12"));
}

TEST(Preprocessor, Line_MissingFilename) {
  PreprocFixture f;
  Preprocess("`line 1\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`line directive requires a quoted filename", 1,
                            "22.12"));
}

TEST(Preprocessor, Line_MissingLevel) {
  PreprocFixture f;
  Preprocess("`line 1 \"somefile\"\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`line directive requires a level (0, 1, or 2)", 1,
                            "22.12"));
}

TEST(Preprocessor, Line_LevelThatIsNoNumber) {
  PreprocFixture f;
  Preprocess("`line 1 \"somefile\" x\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`line directive requires a level (0, 1, or 2)", 1,
                            "22.12"));
}

TEST(Preprocessor, Line_MissingAll) {
  PreprocFixture f;
  Preprocess("`line\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "invalid `line directive: missing or invalid line number", 1, "22.12"));
}

TEST(Preprocessor, Line_ZeroLineNumber_Error) {
  PreprocFixture f;
  Preprocess("`line 0 \"test.sv\" 0\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`line number must be a positive integer", 1,
                            "22.12"));
}

TEST(Preprocessor, Line_NonPositiveNumberNames22_12) {
  PreprocFixture f;
  Preprocess("`line 0 \"f\" 0\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`line number must be a positive integer", 1,
                            "22.12"));
}

TEST(Preprocessor, Line_NegativeLineNumber) {
  PreprocFixture f;
  Preprocess("`line -12 \"somefile\" 0\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "invalid `line directive: missing or invalid line number", 1, "22.12"));
}

TEST(Preprocessor, Line_NonStringFilename) {
  PreprocFixture f;
  Preprocess("`line 1 somefile 2\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`line directive requires a quoted filename", 1,
                            "22.12"));
}

TEST(Preprocessor, Line_UnterminatedFilename) {
  PreprocFixture f;
  Preprocess("`line 1 \"somefile 0\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unterminated string in `line directive", 1,
                            "22.12"));
}

TEST(Preprocessor, Line_TrailingContent_Error) {
  PreprocFixture f;
  Preprocess("`line 1 \"test.sv\" 0 wire x;\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "only whitespace may appear on the same line as `line", 1, "22.12"));
}

TEST(Preprocessor, Line_TrailingComment_Error) {
  PreprocFixture f;
  Preprocess("`line 1 \"test.sv\" 0 // comment\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "only whitespace may appear on the same line as `line", 1, "22.12"));
}

TEST(Preprocessor, Line_TrailingBlockComment_Error) {
  PreprocFixture f;
  Preprocess("`line 1 \"test.sv\" 0 /* comment */\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "only whitespace may appear on the same line as `line", 1, "22.12"));
}

TEST(Preprocessor, Line_NoOutput) {
  PreprocFixture f;
  auto out = Preprocess("`line 10 \"foo.sv\" 0\n", f);
  auto trimmed = out;
  trimmed.erase(0, trimmed.find_first_not_of(" \t\n\r"));
  trimmed.erase(trimmed.find_last_not_of(" \t\n\r") + 1);
  EXPECT_TRUE(trimmed.empty());
}

TEST(Preprocessor, Line_ResetallDoesNotAffect) {
  PreprocFixture f;
  auto out = Preprocess(
      "`line 42 \"override.sv\" 0\n"
      "`resetall\n"
      "at `__FILE__ `__LINE__\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at \"override.sv\" 43"), std::string::npos) << out;
}

TEST(Preprocessor, Line_AffectsUnderscoreLineMacro) {
  PreprocFixture f;
  auto out = Preprocess("`line 100 \"test.sv\" 0\n`__LINE__\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("100"), std::string::npos);
}

TEST(Preprocessor, Line_AffectsUnderscoreFileMacro) {
  PreprocFixture f;
  auto out = Preprocess("`line 1 \"overridden.sv\" 0\n`__FILE__\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("overridden.sv"), std::string::npos);
}

TEST(Preprocessor, Line_InsideModule_NoError) {
  PreprocFixture f;
  Preprocess("module m;\n`line 5 \"inner.sv\" 0\nendmodule\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Line_InsideIfdef_Active) {
  PreprocFixture f;
  auto out = Preprocess(
      "`define HAS_LINE\n`ifdef HAS_LINE\n`line 99 \"cond.sv\" 0\n`endif\n"
      "at `__FILE__ `__LINE__\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at \"cond.sv\" 100"), std::string::npos) << out;
}

TEST(Preprocessor, Line_InsideIfdef_Inactive) {
  PreprocFixture f;
  auto out = Preprocess(
      "`ifdef UNDEF_FLAG\n`line 99 \"cond.sv\" 0\n`endif\n"
      "at `__FILE__ `__LINE__\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at \"<test>\" 4"), std::string::npos) << out;
}

TEST(Preprocessor, Line_MultipleOverrides_LastWins) {
  PreprocFixture f;
  auto out = Preprocess(
      "`line 10 \"first.sv\" 0\n`line 20 \"second.sv\" 0\n"
      "at `__FILE__ `__LINE__\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at \"second.sv\" 20"), std::string::npos) << out;
}

TEST(Preprocessor, Line_LargeLineNumber) {
  PreprocFixture f;
  auto out = Preprocess("`line 999999 \"big.sv\" 0\nat `__LINE__\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at 999999"), std::string::npos) << out;
}

TEST(Preprocessor, Line_TrailingWhitespaceAfterLevel_NoError) {
  PreprocFixture f;
  Preprocess("`line 1 \"test.sv\" 0   \n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Line_BetweenModules_NoInterference) {
  PreprocFixture f;
  auto out = Preprocess(
      "module m1;\nendmodule\n"
      "`line 50 \"mid.sv\" 0\n"
      "module m2;\nendmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("module m1;"), std::string::npos);
  EXPECT_NE(out.find("module m2;"), std::string::npos);
}

TEST(Preprocessor, Line_IncrementAcrossMultipleLines) {
  PreprocFixture f;
  auto out = Preprocess(
      "`line 10 \"f.sv\" 0\n"
      "first\n"
      "second\n"
      "`__LINE__\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("12"), std::string::npos);
}

TEST(Preprocessor, Line_FileOverridePersistsAcrossLines) {
  PreprocFixture f;
  auto out = Preprocess(
      "`line 1 \"persistent.sv\" 0\n"
      "wire a;\n"
      "wire b;\n"
      "`__FILE__\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("persistent.sv"), std::string::npos);
}

TEST(Preprocessor, Line_NaturalCountingStartsAtOne) {
  PreprocFixture f;
  auto out = Preprocess("`__LINE__\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find('1'), std::string::npos);
}

TEST(Preprocessor, Line_NaturalCountingIncrements) {
  PreprocFixture f;
  auto out = Preprocess("a\nb\n`__LINE__\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find('3'), std::string::npos);
}

TEST(Preprocessor, ReportAfterPreprocessingNamesTheFileItWasWrittenIn) {
  PreprocFixture f;
  Arena arena;
  PreprocessAndParseUnder("design.sv",
                          "module m;\n"
                          "endmodule\n"
                          "%\n",
                          f, arena);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expected top-level declaration", 3, "3.12.1"));
  EXPECT_EQ(FirstErrorLocation(f), "design.sv:3:1");
}

TEST(Preprocessor, ReportBelowALineDirectiveTakesTheNameAndNumberItSet) {
  PreprocFixture f;
  Arena arena;
  PreprocessAndParseUnder("generated.sv",
                          "`line 3 \"orig.v\" 2\n"
                          "%\n",
                          f, arena);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expected top-level declaration", 2, "3.12.1"));
  EXPECT_EQ(FirstErrorLocation(f), "orig.v:3:1");
}

TEST(Preprocessor, ReportBelowAMultiLineExpansionStandsAtItsOwnLine) {
  PreprocFixture f;
  Arena arena;
  PreprocessAndParseUnder("design.sv",
                          "`define TWO module m; \\\n"
                          "endmodule\n"
                          "`TWO\n"
                          "%\n",
                          f, arena);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expected top-level declaration", 4, "3.12.1"));
  EXPECT_EQ(FirstErrorLocation(f), "design.sv:4:1");
}

TEST(Preprocessor, ReportInsideAMultiLineExpansionStandsAtTheLineOfTheUse) {
  PreprocFixture f;
  Arena arena;
  PreprocessAndParseUnder("design.sv",
                          "`define BAD module m; \\\n"
                          "endmodule \\\n"
                          "%\n"
                          "`BAD\n",
                          f, arena);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expected top-level declaration", 4, "3.12.1"));
  EXPECT_EQ(FirstErrorLocation(f), "design.sv:4:1");
}

TEST(Preprocessor, ReportBelowALineDirectiveNamingTheEmptyName) {
  PreprocFixture f;
  Arena arena;
  PreprocessAndParseUnder("generated.sv",
                          "`line 5 \"\" 0\n"
                          "%\n",
                          f, arena);
  EXPECT_EQ(FirstErrorLocation(f), ":5:1");
}

TEST(Preprocessor, DISABLED_Line_ASecondSourceFileTakesItsOwnNameAndLineOne) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(f.mgr.AddFile("first.sv", "`line 300 \"over.sv\" 0\n"));
  auto out =
      pp.Preprocess(f.mgr.AddFile("second.sv", "second `__FILE__ `__LINE__\n"));
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("second \"second.sv\" 1"), std::string::npos) << out;
}

TEST(Preprocessor, DISABLED_Line_ARealOrBasedNumberIsRejected) {
  for (const char* number : {"1.5", "8'd5"}) {
    PreprocFixture f;
    Preprocess(std::string("`line ") + number + " \"f.sv\" 0\n", f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "invalid `line directive: missing or invalid line number", 1, "22.12"))
        << number;
  }
}

TEST(Preprocessor, DISABLED_Line_ANumberPast32BitsIsNotWrapped) {
  for (const char* number : {"4294967297", "99999999999999999999"}) {
    PreprocFixture f;
    auto out = Preprocess(
        std::string("`line ") + number + " \"f.sv\" 0\n`__LINE__\n", f);
    bool reported = f.diag.HasErrors();
    EXPECT_TRUE(reported || out.find(number) != std::string::npos)
        << number << " gave " << out;
  }
}

TEST(Preprocessor, DISABLED_Line_CodeBeforeTheDirectiveIsRejected) {
  for (const char* before : {"wire x; ", "/* c */ "}) {
    PreprocFixture f;
    Preprocess(
        std::string("module t;\n") + before + "`line 1 \"f.v\" 0\nendmodule\n",
        f);
    bool reported = false;
    for (const auto& d : f.diag.Diagnostics()) {
      reported = reported || (d.severity == DiagSeverity::kError &&
                              d.loc.line == 2 && d.subclause == "22.12");
    }
    EXPECT_TRUE(reported) << before;
  }
}

TEST(Preprocessor, Line_CommentsOnTheLinesAroundTheDirectiveAreAccepted) {
  PreprocFixture f;
  auto out = Preprocess(
      "// above\n"
      "`line 20 \"f.v\" 0\n"
      "// below\n"
      "at `__LINE__\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at 21"), std::string::npos) << out;
}

struct LineHost {
  const char* opener;
  const char* closer;
};

TEST(Preprocessor, Line_AcceptedAndAppliedInsideEveryBody) {
  for (const auto& h : {
           LineHost{"package p;\n", "endpackage\n"},
           LineHost{"class k;\n", "endclass\n"},
           LineHost{"module m;\nfunction void f();\n",
                    "endfunction\nendmodule\n"},
           LineHost{"module m;\ntask tk();\n", "endtask\nendmodule\n"},
           LineHost{"interface i;\n", "endinterface\n"},
           LineHost{"program g;\n", "endprogram\n"},
           LineHost{"", ""},
       }) {
    PreprocFixture f;
    auto out = Preprocess(std::string(h.opener) +
                              "`line 77 \"h.v\" 0\n"
                              "localparam int L = `__LINE__;\n" +
                              h.closer,
                          f);
    EXPECT_FALSE(f.diag.HasErrors()) << h.opener;
    EXPECT_NE(out.find("L = 77;"), std::string::npos) << h.opener << out;
  }
}

TEST(Preprocessor, ReportBelowTheSecondLineDirectiveOfOneNameTakesItsNumber) {
  PreprocFixture f;
  Arena arena;
  PreprocessAndParseUnder("generated.sv",
                          "`line 3 \"orig.v\" 2\n"
                          "module m; endmodule\n"
                          "`line 40 \"orig.v\" 2\n"
                          "%\n",
                          f, arena);
  EXPECT_EQ(FirstErrorLocation(f), "orig.v:40:1");
}
