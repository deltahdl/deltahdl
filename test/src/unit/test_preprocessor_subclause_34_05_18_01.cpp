#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_preprocessor.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

struct ProtectDigestKeynameSyntaxTest : ::testing::Test {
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

TEST_F(ProtectDigestKeynameSyntaxTest, PragmaProtectDigestKeynameConsumed) {
  auto result = Preprocess("`pragma protect digest_keyname = \"key1\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("key1"), std::string::npos);
}

TEST_F(ProtectDigestKeynameSyntaxTest,
       DigestKeynameDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect digest_keyname = \"key1\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

TEST_F(ProtectDigestKeynameSyntaxTest,
       DigestKeynameStringArgumentWithSpacesConsumed) {
  auto result =
      Preprocess("`pragma protect digest_keyname = \"project alpha key\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("project alpha key"), std::string::npos);
}

constexpr std::string_view kOwnerLine =
    "`pragma protect digest_keyowner=\"sigil-guild\"\n";
constexpr std::string_view kDigestKey = "the-sigil-signing-key";
constexpr std::string_view kDecoyKey = "the-decoy-signing-key";

std::string NamesDigestKey(std::string_view value) {
  std::string directive = "`pragma protect digest_keyname=";
  directive.append(value).append("\n");
  return directive;
}

std::string DigestKeyChosen(const std::string& src,
                            std::string_view held_name) {
  PreprocConfig config;
  config.protect_keys.Add(
      {"sigil-guild", std::string(held_name), std::string(kDigestKey)});
  config.protect_keys.Add({"sigil-guild", "sigil-8", std::string(kDecoyKey)});
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Preprocessor pp(mgr, diag, config);
  pp.Preprocess(mgr.AddFile("<test>", src));
  EXPECT_FALSE(diag.HasErrors()) << src;
  return std::string(pp.DigestKeyInEffect());
}

TEST(ProtectDigestKeynameSyntax, TheStringAgainstTheKeywordNamesTheKey) {
  EXPECT_EQ(
      DigestKeyChosen(std::string(kOwnerLine) + NamesDigestKey("\"sigil-7\""),
                      "sigil-7"),
      kDigestKey);
}

TEST(ProtectDigestKeynameSyntax, TheStringAgainstTheKeywordIsNoDefault) {
  std::string src = "`pragma protect data_keyname=\"sigil-8\"\n";
  src += kOwnerLine;
  src += NamesDigestKey("\"sigil-7\"");
  EXPECT_EQ(DigestKeyChosen(src, "sigil-7"), kDigestKey);
}

TEST(ProtectDigestKeynameSyntax, ANameHoldingSpacesIsOneValue) {
  EXPECT_EQ(DigestKeyChosen(std::string(kOwnerLine) +
                                NamesDigestKey("\"the winter sigil\""),
                            "the winter sigil"),
            kDigestKey);
}

TEST(ProtectDigestKeynameSyntax, ABareIdentifierIsOneWrittenThingToo) {
  EXPECT_EQ(DigestKeyChosen(std::string(kOwnerLine) + NamesDigestKey("sigil_7"),
                            "sigil_7"),
            kDigestKey);
}

TEST(ProtectDigestKeynameSyntax, AListLeavesTheNameAlreadyWrittenStanding) {
  std::string src = NamesDigestKey("\"sigil-7\"");
  src += NamesDigestKey("(held_by=\"acme\")");
  src += kOwnerLine;
  EXPECT_EQ(DigestKeyChosen(src, "sigil-7"), kDigestKey);
}

TEST(ProtectDigestKeynameSyntax, AListOnItsOwnNamesNoKey) {
  std::string src = NamesDigestKey("(held_by=\"acme\")");
  src += kOwnerLine;
  EXPECT_TRUE(DigestKeyChosen(src, "(held_by=\"acme\")").empty());
}

TEST(ProtectDigestKeynameSyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect digest_keyname =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

}  // namespace
