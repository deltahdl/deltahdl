#include <gtest/gtest.h>

#include <cstddef>
#include <string>

#include "fixture_preprocessor.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

TEST(FileAndLineMacroPreprocessing, File_ExpandsToStringLiteral) {
  PreprocFixture f;
  auto result = Preprocess("`__FILE__\n", f);

  EXPECT_NE(result.find("\"<test>\""), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, File_UsesToolOpenedPath) {
  PreprocFixture f;
  auto fid = f.mgr.AddFile("/full/path/to/design.sv", "`__FILE__\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);
  EXPECT_NE(result.find("\"/full/path/to/design.sv\""), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, Line_ExpandsOnSecondLine) {
  PreprocFixture f;
  auto result = Preprocess("line1\n`__LINE__\n", f);
  EXPECT_NE(result.find('2'), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, File_InlineInExpression) {
  PreprocFixture f;
  auto result = Preprocess("$display(`__FILE__);\n", f);
  EXPECT_NE(result.find("$display(\"<test>\");"), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, Line_InlineInExpression) {
  PreprocFixture f;
  auto result = Preprocess("$display(`__LINE__);\n", f);
  EXPECT_NE(result.find("$display(1);"), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, FileAndLine_SameLine) {
  PreprocFixture f;
  auto result = Preprocess("$display(`__FILE__, `__LINE__);\n", f);
  EXPECT_NE(result.find("\"<test>\""), std::string::npos);
  EXPECT_NE(result.find('1'), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, Line_DifferentValuesOnDifferentLines) {
  PreprocFixture f;
  auto result = Preprocess("`__LINE__\n`__LINE__\n`__LINE__\n", f);
  EXPECT_NE(result.find('1'), std::string::npos);
  EXPECT_NE(result.find('2'), std::string::npos);
  EXPECT_NE(result.find('3'), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, LineDirective_AffectsLineMacro) {
  PreprocFixture f;
  auto result = Preprocess("`line 100 \"test.sv\" 0\n`__LINE__\n", f);

  EXPECT_NE(result.find("100"), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, LineDirective_AffectsFileMacro) {
  PreprocFixture f;
  auto result = Preprocess("`line 1 \"overridden.sv\" 0\n`__FILE__\n", f);
  EXPECT_NE(result.find("\"overridden.sv\""), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, LineDirective_AffectsFileMacroInLine) {
  PreprocFixture f;
  auto result =
      Preprocess("`line 1 \"overridden.sv\" 0\n$display(`__FILE__);\n", f);
  EXPECT_NE(result.find("$display(\"overridden.sv\");"), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, FileAndLine_InsideIfdef) {
  PreprocFixture f;
  auto result = Preprocess(
      "`define ACTIVE\n`ifdef ACTIVE\n`__FILE__\n`__LINE__\n`endif\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("\"<test>\""), std::string::npos);

  EXPECT_NE(result.find('4'), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, FileAndLine_InsideInactiveIfdef) {
  PreprocFixture f;
  auto result = Preprocess("`ifdef UNDEF\n`__FILE__\n`__LINE__\n`endif\n", f);
  EXPECT_FALSE(f.diag.HasErrors());

  EXPECT_EQ(result.find("\"<test>\""), std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, File_CannotRedefine) {
  PreprocFixture f;
  Preprocess("`define __FILE__ \"bad\"\n", f);

  auto result = Preprocess("`__FILE__\n", f);

  EXPECT_NE(result.find('"'), std::string::npos);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "redefining compiler directive '__FILE__'", 1,
                            "22.5.1"));
}

TEST(FileAndLineMacroPreprocessing, File_MultipleOnSameLine) {
  PreprocFixture f;
  auto result = Preprocess("`__FILE__ `__FILE__\n", f);
  size_t first = result.find("\"<test>\"");
  EXPECT_NE(first, std::string::npos);
  size_t second = result.find("\"<test>\"", first + 1);
  EXPECT_NE(second, std::string::npos);
}

TEST(FileAndLineMacroPreprocessing, Line_StandaloneDirective) {
  PreprocFixture f;
  auto result = Preprocess("`__LINE__\n", f);
  auto trimmed = result;
  trimmed.erase(0, trimmed.find_first_not_of(" \t\n\r"));
  trimmed.erase(trimmed.find_last_not_of(" \t\n\r") + 1);
  EXPECT_EQ(trimmed, "1");
}

TEST(Preprocessor, FileAfterALineNamingTheEmptyNameIsEmpty) {
  PreprocFixture f;
  auto out = Preprocess(
      "`line 5 \"\" 0\n"
      "`__FILE__\n"
      "x = `__FILE__;\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("\n\"\"\n"), std::string::npos) << out;
  EXPECT_NE(out.find("x = \"\";"), std::string::npos) << out;
}

TEST(FileAndLineMacroPreprocessing,
     Line_BlockCommentAndContinuedDefineLinesAreCounted) {
  PreprocFixture f;
  auto out = Preprocess(
      "/* one\n"
      "   two\n"
      "   three */\n"
      "`define X 1 \\\n"
      "  + 2\n"
      "at `__LINE__\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("at 6"), std::string::npos) << out;
}

TEST(FileAndLineMacroPreprocessing,
     Line_TheLineAfterASplitUsageKeepsItsOwnNumber) {
  PreprocFixture f;
  auto out = Preprocess(
      "`define PAIR(a, b) a b\n"
      "`PAIR(x,\n"
      "  y)\n"
      "after `__LINE__\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("after 4"), std::string::npos) << out;
}

TEST(FileAndLineMacroPreprocessing, Line_InAMacroBodyTakesTheLineOfTheUse) {
  PreprocFixture f;
  auto out = Preprocess(
      "`define L `__LINE__\n"
      "`define ML first `__LINE__ \\\n"
      "  second `__LINE__\n"
      "\n"
      "single `L\n"
      "`ML\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("single 5"), std::string::npos) << out;
  EXPECT_NE(out.find("first 6"), std::string::npos) << out;
  EXPECT_NE(out.find("second 6"), std::string::npos) << out;
}
