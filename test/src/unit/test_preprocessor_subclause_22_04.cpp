#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_preprocessor.h"
#include "helpers_reported_error.h"

using namespace delta;
TEST(Preprocessor, Include_EmptyFilename) {
  PreprocFixture f;
  Preprocess("`include \"\"\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "`include filename is empty",
                            1, "22.4"));
}

TEST(Preprocessor, Include_MissingFilename) {
  PreprocFixture f;
  Preprocess("`include\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`include requires a filename", 1, "22.4"));
}

TEST(Preprocessor, Include_InsideIfdef_Inactive) {
  PreprocFixture f;
  auto result = Preprocess(
      "`ifdef UNDEFINED_MACRO\n"
      "`include \"nonexistent_file.svh\"\n"
      "`endif\n"
      "module m; endmodule\n",
      f);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("module m;"), std::string::npos);
}

TEST(Preprocessor, UnclosedIncludeFileNameIsReported) {
  struct Case {
    const char* directive;
    const char* message;
  };
  for (const Case& c : {Case{"`include \"abc.svh\n",
                             "`include file name is missing its closing \""},
                        Case{"`include <abc.svh\n",
                             "`include file name is missing its closing >"},
                        Case{"`include \"\n",
                             "`include file name is missing its closing \""}}) {
    PreprocFixture f;
    Preprocess(c.directive, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), c.message, 1, "22.4"))
        << c.directive;
  }
}

TEST(Preprocessor, OnlyACommentMayFollowAnIncludeFileName) {
  PreprocFixture f;
  Preprocess(
      "`include </a.vh> x\n"
      "`include </a.vh> xy\n"
      "`include </a.vh> /x\n"
      "`include </a.vh> // c\n"
      "`include </a.vh> /* c */\n",
      f);
  const std::string kMessage =
      "only whitespace or a comment may follow `include filename";
  for (uint32_t line : {1U, 2U, 3U}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, line, "22.4"))
        << line;
  }
  for (uint32_t line : {4U, 5U}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kMessage, line, "22.4"))
        << line;
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "absolute path not allowed with angle-bracket `include", line, "22.4"))
        << line;
  }
}
