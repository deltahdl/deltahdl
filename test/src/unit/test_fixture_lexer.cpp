#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include "fixture_lexer.h"
#include "helpers_reported_error.h"
#include "lexer/token.h"

using namespace delta;

namespace {

constexpr const char* kUnclosedString = "\"never closed\n";

void LexOneTokenNobodyReads() { auto r = LexOne(kUnclosedString); }

TEST(LexerFixture, LexOneFailsTheCaseThatNeverReadsALexicalError) {
  EXPECT_NONFATAL_FAILURE(LexOneTokenNobodyReads(),
                          "the source drew an error the case never read");
  EXPECT_NONFATAL_FAILURE(LexOneTokenNobodyReads(), kUnclosedString);
}

TEST(LexerFixture, LexOneRaisesNothingForTheCaseThatReadsTheError) {
  auto r = LexOne(kUnclosedString);

  EXPECT_TRUE(ReportedError(r.diags, "unterminated string literal", 1, "5.9"));
}

TEST(LexerFixture, LexOneRaisesNothingForAnAcceptedSource) {
  auto r = LexOne("module");

  EXPECT_EQ(r.token.kind, TokenKind::kKwModule);
}

TEST(LexerFixture, LexFailsTheCaseWhenTheSourceDrawsALexicalError) {
  EXPECT_NONFATAL_FAILURE(Lex(kUnclosedString),
                          "the source drew a lexical error");
  EXPECT_NONFATAL_FAILURE(Lex(kUnclosedString), kUnclosedString);
}

TEST(LexerFixture, LexRaisesNothingForAnAcceptedSource) {
  EXPECT_EQ(Lex("module m;").size(), 4u);
}

}  // namespace
