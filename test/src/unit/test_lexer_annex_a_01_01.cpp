#include <gtest/gtest.h>

#include <string>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_reported_error.h"
#include "lexer/lexer.h"
#include "lexer/token.h"

using namespace delta;

namespace {

struct LexedFilePathSpec {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Token token;

  explicit LexedFilePathSpec(const std::string& src) {
    auto fid = mgr.AddFile("<test>", src);
    Lexer lexer(mgr.FileContent(fid), fid, diag);
    token = lexer.NextFilePathSpec();
  }
};

TEST(FilePathSpecLexing, SimpleFilename) {
  LexedFilePathSpec r("file.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "file.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, AbsolutePath) {
  LexedFilePathSpec r("/proj/rtl/top.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "/proj/rtl/top.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, RelativeDotSlash) {
  LexedFilePathSpec r("./dir/file.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "./dir/file.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, RelativeParentDir) {
  LexedFilePathSpec r("../rtl/file.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "../rtl/file.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, WildcardStar) {
  LexedFilePathSpec r("*.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "*.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, WildcardQuestion) {
  LexedFilePathSpec r("?.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "?.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, HierarchicalWildcard) {
  LexedFilePathSpec r(".../file.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, ".../file.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, DirectoryTrailingSlash) {
  LexedFilePathSpec r("/proj/rtl/");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "/proj/rtl/");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, MultipleDots) {
  LexedFilePathSpec r("file.name.ext.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "file.name.ext.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, QuotedPath) {
  LexedFilePathSpec r("\"file.v\"");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "\"file.v\"");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, EnvironmentVariable) {
  LexedFilePathSpec r("$PROJ/rtl/*.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "$PROJ/rtl/*.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, TildePath) {
  LexedFilePathSpec r("~/proj/file.v");
  EXPECT_EQ(r.token.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(r.token.text, "~/proj/file.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, StopsAtSpace) {
  LexedFilePathSpec r("path.v rest");
  EXPECT_EQ(r.token.text, "path.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, StopsAtTab) {
  LexedFilePathSpec r("path.v\trest");
  EXPECT_EQ(r.token.text, "path.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, StopsAtNewline) {
  LexedFilePathSpec r("path.v\nrest");
  EXPECT_EQ(r.token.text, "path.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, StopsAtComma) {
  LexedFilePathSpec r("path.v,rest");
  EXPECT_EQ(r.token.text, "path.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, StopsAtSemicolon) {
  LexedFilePathSpec r("path.v;");
  EXPECT_EQ(r.token.text, "path.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, SkipsLeadingSpaces) {
  LexedFilePathSpec r("   path.v");
  EXPECT_EQ(r.token.text, "path.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, SkipsLeadingLineComment) {
  LexedFilePathSpec r("// comment\npath.v");
  EXPECT_EQ(r.token.text, "path.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, SkipsLeadingBlockComment) {
  LexedFilePathSpec r("/* comment */path.v");
  EXPECT_EQ(r.token.text, "path.v");
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, SourceLocationAtStart) {
  LexedFilePathSpec r("path.v");
  EXPECT_EQ(r.token.loc.line, 1u);
  EXPECT_EQ(r.token.loc.column, 1u);
}

TEST(FilePathSpecLexing, SourceLocationAfterWhitespace) {
  LexedFilePathSpec r("  path.v");
  EXPECT_EQ(r.token.loc.line, 1u);
  EXPECT_EQ(r.token.loc.column, 3u);
}

TEST(FilePathSpecLexing, SourceLocationAfterComment) {
  LexedFilePathSpec r("// comment\npath.v");
  EXPECT_EQ(r.token.loc.line, 2u);
  EXPECT_EQ(r.token.loc.column, 1u);
}

TEST(FilePathSpecLexing, EmptyInput) {
  LexedFilePathSpec r("");
  EXPECT_EQ(r.token.kind, TokenKind::kEof);
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, WhitespaceOnly) {
  LexedFilePathSpec r("   ");
  EXPECT_EQ(r.token.kind, TokenKind::kEof);
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, CommentOnly) {
  LexedFilePathSpec r("// just a comment\n");
  EXPECT_EQ(r.token.kind, TokenKind::kEof);
  EXPECT_FALSE(r.diag.HasErrors());
}

TEST(FilePathSpecLexing, ErrorCommaImmediate) {
  LexedFilePathSpec r(",rest");
  EXPECT_EQ(r.token.kind, TokenKind::kEof);
  EXPECT_TRUE(ReportedError(r.diag.Diagnostics(),
                            "expected file path specification", 1, "33.3.1"));
}

TEST(FilePathSpecLexing, MissingSpecificationNames33_3_1) {
  LexedFilePathSpec r(";");
  EXPECT_EQ(r.token.kind, TokenKind::kEof);
  EXPECT_TRUE(ReportedError(r.diag.Diagnostics(),
                            "expected file path specification", 1, "33.3.1"));
}

TEST(FilePathSpecLexing, ConsecutiveCallsSeparatedByWhitespace) {
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  std::string src = "path1 path2";
  auto fid = mgr.AddFile("<test>", src);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  auto tok1 = lexer.NextFilePathSpec();
  auto tok2 = lexer.NextFilePathSpec();
  EXPECT_EQ(tok1.text, "path1");
  EXPECT_EQ(tok2.text, "path2");
  EXPECT_FALSE(diag.HasErrors());
}

TEST(FilePathSpecLexing, ConsecutiveCallsWithEof) {
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  std::string src = "only_path";
  auto fid = mgr.AddFile("<test>", src);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  auto tok1 = lexer.NextFilePathSpec();
  auto tok2 = lexer.NextFilePathSpec();
  EXPECT_EQ(tok1.kind, TokenKind::kStringLiteral);
  EXPECT_EQ(tok1.text, "only_path");
  EXPECT_EQ(tok2.kind, TokenKind::kEof);
}

}  // namespace
