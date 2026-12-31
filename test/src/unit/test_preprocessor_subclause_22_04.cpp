#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_include_files_in_memory.h"
#include "fixture_preprocessor.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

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

namespace {

std::string TextOf(std::string_view path) {
  std::string text = "text_of ";
  text.append(path).append(" ;\n");
  return text;
}

struct IncludeSearch {
  PreprocFixture f;
  IncludeFilesInMemory files;
  std::string out;

  IncludeSearch(const std::string& directive,
                const std::vector<std::string>& present) {
    for (const std::string& path : present) files.texts[path] = TextOf(path);
    PreprocConfig config = files.Config();
    config.include_dirs = {"first", "second"};
    Preprocessor pp(f.mgr, f.diag, config);
    out = pp.Preprocess(f.mgr.AddFile("src/top.sv", directive + "\n"));
  }
};

std::string LevelName(int level) {
  return "level_" + std::to_string(level) + ".svh";
}

std::string LevelIncluding(int level) {
  return "`include \"" + LevelName(level) + "\"\n";
}

}  // namespace

TEST(IncludeDirective, TheTextOfTheFileStandsInItsPlace) {
  IncludeFilesInMemory files;
  files.texts["defs.svh"] = "wire held;\n";
  PreprocFixture f;
  const std::string kOut = Preprocess(
      "int before;\n"
      "`include \"defs.svh\"\n"
      "int after;\n",
      f, files.Config());
  EXPECT_FALSE(f.diag.HasErrors());
  const size_t kBefore = kOut.find("int before;");
  const size_t kHeld = kOut.find("wire held;", kBefore);
  ASSERT_NE(kHeld, std::string::npos) << kOut;
  EXPECT_NE(kOut.find("int after;", kHeld), std::string::npos) << kOut;
}

TEST(IncludeDirective, OnlyACommentMayStandAheadOfIt) {
  IncludeFilesInMemory files;
  files.texts["defs.svh"] = "wire held;\n";
  PreprocFixture f;
  Preprocess(
      "wire a; `include \"defs.svh\"\n"
      "/* lead */ `include \"defs.svh\"\n",
      f, files.Config());
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "only white space or a comment may precede `include on its line", 1,
      "22.4"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 2));
}

TEST(IncludeDirective, FifteenLevelsAreReadAndASixteenthIsReported) {
  IncludeFilesInMemory files;
  for (int level = 1; level < 15; ++level) {
    files.texts[LevelName(level)] = LevelIncluding(level + 1);
  }
  files.texts[LevelName(15)] = "wire deepest;\n";
  PreprocFixture f;
  EXPECT_NE(
      Preprocess(LevelIncluding(1), f, files.Config()).find("wire deepest;"),
      std::string::npos);
  EXPECT_FALSE(f.diag.HasErrors());

  files.texts[LevelName(15)] = LevelIncluding(16);
  files.texts[LevelName(16)] = "wire deepest;\n";
  PreprocFixture deeper;
  EXPECT_EQ(Preprocess(LevelIncluding(1), deeper, files.Config())
                .find("wire deepest;"),
            std::string::npos);
  EXPECT_TRUE(ReportedError(deeper.diag.Diagnostics(),
                            "include depth exceeds maximum of 15", 1, ""));
}

TEST(IncludeDirective, EachFormSearchesItsPlacesInTurn) {
  struct Case {
    const char* directive;
    std::vector<std::string> present;
    const char* read;
  };
  for (const Case& c : {
           Case{"`include \"defs.svh\"",
                {"defs.svh", "src/defs.svh", "first/defs.svh"},
                "defs.svh"},
           Case{"`include \"defs.svh\"",
                {"src/defs.svh", "first/defs.svh"},
                "src/defs.svh"},
           Case{"`include \"defs.svh\"",
                {"first/defs.svh", "second/defs.svh"},
                "first/defs.svh"},
           Case{
               "`include \"defs.svh\"", {"second/defs.svh"}, "second/defs.svh"},
           Case{"`include <defs.svh>",
                {"defs.svh", "src/defs.svh", "second/defs.svh"},
                "second/defs.svh"},
           Case{"`include \"/store/defs.svh\"",
                {"/store/defs.svh", "first//store/defs.svh"},
                "/store/defs.svh"},
       }) {
    IncludeSearch search(c.directive, c.present);
    EXPECT_FALSE(search.f.diag.HasErrors()) << c.read;
    EXPECT_NE(search.out.find(TextOf(c.read)), std::string::npos)
        << c.directive << " should read " << c.read << ":\n"
        << search.out;
  }
}

TEST(IncludeDirective, AFileInNoneOfItsPlacesIsReported) {
  struct Case {
    const char* directive;
    std::vector<std::string> present;
    const char* message;
  };
  for (const Case& c : {
           Case{"`include \"defs.svh\"",
                {"third/defs.svh"},
                "cannot find include file 'defs.svh'"},
           Case{"`include <defs.svh>",
                {"defs.svh", "src/defs.svh"},
                "cannot find include file 'defs.svh'"},
           Case{"`include \"/store/defs.svh\"",
                {"first//store/defs.svh"},
                "cannot find include file '/store/defs.svh'"},
       }) {
    IncludeSearch search(c.directive, c.present);
    EXPECT_TRUE(ReportedError(search.f.diag.Diagnostics(), c.message, 1, ""))
        << c.directive;
    EXPECT_EQ(search.out.find("text_of"), std::string::npos) << search.out;
  }
}

TEST(IncludeDirective, AFileThatCannotBeReadIsReported) {
  IncludeFilesInMemory files;
  files.unreadable = "parts";
  PreprocFixture f;
  Preprocess("`include \"parts\"\n", f, files.Config());
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot read include file 'parts': Is a directory",
                            1, ""));
}
