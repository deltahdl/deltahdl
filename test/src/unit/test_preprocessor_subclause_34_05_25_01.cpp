#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_preprocessor.h"
#include "helpers_keyword_probe.h"
#include "helpers_protect_keys.h"
#include "helpers_protect_keyword_value.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

struct ProtectKeyKeynameSyntaxTest : ::testing::Test {
 protected:
  std::string Preprocess(const std::string& src) {
    auto fid = mgr_.AddFile("<test>", src);
    Preprocessor pp(mgr_, diag_, config_);
    return pp.Preprocess(fid);
  }

  SourceManager mgr_;
  GuardedDiagEngine diag_{mgr_};
  PreprocConfig config_;
};

namespace {

TEST_F(ProtectKeyKeynameSyntaxTest, PragmaProtectKeyKeynameConsumed) {
  auto result = Preprocess("`pragma protect key_keyname = \"acme-key\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("acme-key"), std::string::npos);
}

TEST_F(ProtectKeyKeynameSyntaxTest,
       KeyKeynameDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect key_keyname = \"acme-key\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

TEST_F(ProtectKeyKeynameSyntaxTest,
       KeyKeynameStringArgumentWithSpacesConsumed) {
  auto result =
      Preprocess("`pragma protect key_keyname = \"acme rsa key 1\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("acme rsa key 1"), std::string::npos);
}

constexpr std::string_view kEntity = "meridian-trust";
constexpr std::string_view kFirstKeyName = "wrapping-2026";
constexpr std::string_view kSecondKeyName = "wrapping-2027";
constexpr std::string_view kIdentifierKeyName = "wrapping2026";

std::string NamesKey(std::string_view value) {
  std::string directive = "`pragma protect key_keyname=";
  directive.append(value).append("\n");
  return directive;
}

std::string NamesTheEntity() {
  std::string directive = "`pragma protect key_keyowner=\"";
  directive.append(kEntity).append("\"\n");
  return directive;
}

PreprocConfig ProbeKeyNamed(std::string_view name,
                            std::string_view other_name = kSecondKeyName) {
  PreprocConfig config;
  config.protect_keys.Add(KeyOf(kEntity, name, kProbeKey));
  config.protect_keys.Add(KeyOf(kEntity, other_name, kDecoyKey));
  return config;
}

TEST(ProtectKeyKeynameSyntax, TheStringAgainstTheKeywordNamesTheKey) {
  EXPECT_TRUE(
      KeyBlockOpensAfter(NamesTheEntity() + NamesKey(InQuotes(kFirstKeyName)),
                         ProbeKeyNamed(kFirstKeyName)));
}

TEST(ProtectKeyKeynameSyntax, ABareIdentifierIsOneWrittenThingToo) {
  EXPECT_TRUE(
      KeyBlockOpensAfter(NamesTheEntity() + NamesKey(kIdentifierKeyName),
                         ProbeKeyNamed(kIdentifierKeyName)));
}

TEST(ProtectKeyKeynameSyntax, TheWholeOfASpaceBearingStringStandsInEffect) {
  EXPECT_TRUE(KeyBlockOpensAfter(
      NamesTheEntity() + NamesKey(InQuotes("acme rsa key 1")),
      ProbeKeyNamed("acme rsa key 1")));
}

TEST(ProtectKeyKeynameSyntax, AListLeavesTheKeyAlreadyNamed) {
  std::string src = NamesTheEntity();
  src += NamesKey(InQuotes(kFirstKeyName));
  src += NamesKey("(held_by=\"meridian-trust\")");
  EXPECT_TRUE(KeyBlockOpensAfter(src, ProbeKeyNamed(kFirstKeyName)));
}

TEST(ProtectKeyKeynameSyntax, AListOnItsOwnNamesNoKey) {
  constexpr std::string_view kList = "(held_by=\"meridian-trust\")";
  EXPECT_TRUE(KeyBlockStaysSealedAfter(NamesTheEntity() + NamesKey(kList),
                                       ProbeKeyNamed(kList)));
}

TEST(ProtectKeyKeynameSyntax, TheKeywordStandingAloneNamesNoKey) {
  EXPECT_TRUE(KeyBlockStaysSealedAfter(
      NamesTheEntity() + "`pragma protect key_keyname\n",
      ProbeKeyNamed(kFirstKeyName)));
}

TEST(ProtectKeyKeynameSyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect key_keyname =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

TEST(ProtectKeyKeynameSyntax, ANameMerelyOpeningWithTheKeywordIsNotIt) {
  EXPECT_TRUE(KeyBlockStaysSealedAfter(
      NamesTheEntity() + "`pragma protect key_keynames=\"wrapping-2026\"\n",
      ProbeKeyNamed(kFirstKeyName)));
}

TEST(ProtectKeyKeynameSyntax, TheNameDecidesWhichKeyIsReached) {
  std::string first = NamesTheEntity() + NamesKey(InQuotes(kFirstKeyName));
  std::string second = NamesTheEntity() + NamesKey(InQuotes(kSecondKeyName));
  EXPECT_TRUE(KeyBlockOpensAfter(first, ProbeKeyNamed(kFirstKeyName)));
  EXPECT_TRUE(KeyBlockStaysSealedAfter(second, ProbeKeyNamed(kFirstKeyName)));
  EXPECT_TRUE(
      KeyBlockOpensAfter(second, ProbeKeyNamed(kSecondKeyName, kFirstKeyName)));
}

}  // namespace
