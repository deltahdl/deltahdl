#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

struct ProtectDigestKeyownerSyntaxTest : ::testing::Test {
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

TEST_F(ProtectDigestKeyownerSyntaxTest, PragmaProtectDigestKeyownerConsumed) {
  auto result = Preprocess("`pragma protect digest_keyowner = \"Acme Corp\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("Acme Corp"), std::string::npos);
}

TEST_F(ProtectDigestKeyownerSyntaxTest,
       DigestKeyownerDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect digest_keyowner = \"Acme "
      "Corp\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

constexpr std::string_view kDigestKeyName = "digest-2026";
constexpr std::string_view kDigestKey = "the-digest-signing-key";

std::string NamesDigestEntity(std::string_view value) {
  std::string directive = "`pragma protect digest_keyowner=";
  directive.append(value).append("\n");
  return directive;
}

std::string DigestKeyChosen(const std::string& src, std::string_view owner) {
  ProtectKeyList keys;
  keys.Add({std::string(owner), std::string(kDigestKeyName),
            std::string(kDigestKey)});
  PreprocConfig config;
  config.protect_keys = keys;
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Preprocessor pp(mgr, diag, config);
  std::string read = src;
  read.append("`pragma protect digest_keyname=\"")
      .append(kDigestKeyName)
      .append("\"\n");
  pp.Preprocess(mgr.AddFile("<test>", read));
  EXPECT_FALSE(diag.HasErrors()) << src;
  return std::string(pp.DigestKeyInEffect());
}

TEST(ProtectDigestKeyownerSyntax, TheStringAgainstTheKeywordNamesTheEntity) {
  EXPECT_EQ(DigestKeyChosen(NamesDigestEntity("\"Acme Corp\""), "Acme Corp"),
            kDigestKey);
}

TEST(ProtectDigestKeyownerSyntax, ABareIdentifierIsOneWrittenThingToo) {
  EXPECT_EQ(DigestKeyChosen(NamesDigestEntity("acme_corp"), "acme_corp"),
            kDigestKey);
}

TEST(ProtectDigestKeyownerSyntax, AListNamesNoEntityAndLeavesTheDefault) {
  std::string src = "`pragma protect data_keyowner=\"Acme Corp\"\n";
  src += NamesDigestEntity("(division=\"Widgets\")");
  EXPECT_EQ(DigestKeyChosen(src, "Acme Corp"), kDigestKey);
}

TEST(ProtectDigestKeyownerSyntax, AListOnItsOwnNamesNoEntity) {
  EXPECT_TRUE(DigestKeyChosen(NamesDigestEntity("(division=\"Widgets\")"),
                              "(division=\"Widgets\")")
                  .empty());
}

}  // namespace
