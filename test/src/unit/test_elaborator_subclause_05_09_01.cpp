#include <gtest/gtest.h>

#include <cstdint>

#include "elaborator/const_eval.h"
#include "fixture_elaborator.h"
#include "fixture_evaluator.h"
#include "helpers_reported_error.h"

namespace {

TEST(LexicalConventionElaboration, StringWithNamedEscapeElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  initial $display(\"hello\\nworld\");\n"
             "endmodule\n"));
}

TEST(LexicalConventionElaboration, StringWithOctalEscapeElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  byte c;\n"
             "  initial c = \"\\101\";\n"
             "endmodule\n"));
}

TEST(LexicalConventionElaboration,
     DisplayArgumentWithXDigitInHexEscapeIsRejected) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "module t;\n"
      "  initial $display(\"\\x4x\");\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "hex escape", 2, "5.9.1"));
}

TEST(LexicalConventionElaboration,
     DisplayArgumentWithZDigitInOctalEscapeIsRejected) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "module t;\n"
      "  initial $display(\"\\1z\");\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "octal escape", 2, "5.9.1"));
}

struct EscapeCase {
  const char* literal;
  int64_t characters;
};

void ExpectCharacters(const EscapeCase& c) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom(c.literal, f)), c.characters)
      << c.literal;
}

TEST(LexicalConventionElaboration, NamedEscapesGiveTheirCharacter) {
  const EscapeCase kCases[] = {
      {R"("\n")", 0x0A}, {R"("\t")", 0x09},     {R"("\\")", 0x5C},
      {R"("\"")", 0x22}, {R"("\v")", 0x0B},     {R"("\f")", 0x0C},
      {R"("\a")", 0x07}, {R"("""\t""")", 0x09},
  };
  for (const auto& c : kCases) ExpectCharacters(c);
}

TEST(LexicalConventionElaboration, NumericEscapesGiveTheirCharacter) {
  const EscapeCase kCases[] = {
      {R"("\x4a")", 0x4A},   {R"("\x4B")", 0x4B},   {R"("\x4")", 0x04},
      {R"("\x4g")", 0x0467}, {R"("\x4G")", 0x0447}, {R"("\x4!")", 0x0421},
      {R"("\x4:")", 0x043A}, {R"("\101")", 0x41},   {R"("\1 ")", 0x0120},
      {R"("\18")", 0x0138},
  };
  for (const auto& c : kCases) ExpectCharacters(c);
}

TEST(LexicalConventionElaboration, AnEscapeOutsideTheTableKeepsItsCharacter) {
  const EscapeCase kCases[] = {
      {R"("\b")", 0x62},
      {R"("\8")", 0x38},
      {R"("\%")", 0x25},
      {R"("\xg")", 0x7867},
  };
  for (const auto& c : kCases) ExpectCharacters(c);
}

TEST(LexicalConventionElaboration, AThirdBackslashContinuesTheLine) {
  const EscapeCase kCases[] = {
      {"\"\\\\\\\nb\"", 0x5C62},
      {"\"a\\\nb\"", 0x6162},
  };
  for (const auto& c : kCases) ExpectCharacters(c);
}

}  // namespace
