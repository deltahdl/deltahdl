#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_preprocessor.h"
#include "helpers_keyword_probe.h"
#include "helpers_protect_keys.h"
#include "helpers_protect_keyword_value.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

struct ProtectKeyKeyownerSyntaxTest : ::testing::Test {
 protected:
  std::string Preprocess(const std::string& src) {
    auto fid = mgr_.AddFile("<test>", src);
    Preprocessor pp(mgr_, diag_, config_);
    return pp.Preprocess(fid);
  }

  SourceManager mgr_;
  DiagEngine diag_{mgr_};
  PreprocConfig config_;
};

namespace {

TEST_F(ProtectKeyKeyownerSyntaxTest, PragmaProtectKeyKeyownerConsumed) {
  auto result = Preprocess("`pragma protect key_keyowner = \"Acme Corp\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("Acme Corp"), std::string::npos);
}

TEST_F(ProtectKeyKeyownerSyntaxTest,
       KeyKeyownerDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect key_keyowner = \"Acme Corp\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

constexpr std::string_view kFirstEntity = "meridian-trust";
constexpr std::string_view kSecondEntity = "cerulean-vault";
constexpr std::string_view kSharedKeyName = "wrapping-2027";

constexpr std::string_view kIdentifierEntity = "meridiantrust";

std::string NamesEntity(std::string_view value) {
  std::string directive = "`pragma protect key_keyowner=";
  directive.append(value).append("\n");
  return directive;
}

std::string NamesTheKey() {
  std::string directive = "`pragma protect key_keyname=\"";
  directive.append(kSharedKeyName).append("\"\n");
  return directive;
}

PreprocConfig ProbeKeyUnder(std::string_view entity,
                            std::string_view other_entity = kSecondEntity) {
  PreprocConfig config;
  config.protect_keys.Add(KeyOf(entity, kSharedKeyName, kProbeKey));
  config.protect_keys.Add(KeyOf(other_entity, kSharedKeyName, kDecoyKey));
  return config;
}

bool KeyBlockOpensAfter(const std::string& src, const PreprocConfig& config) {
  KeywordProbe probe(config);
  probe.Read(src);
  return probe.KeyBlockProbeOpens();
}

TEST(ProtectKeyKeyownerSyntax, TheStringAgainstTheKeywordNamesTheEntity) {
  EXPECT_TRUE(
      KeyBlockOpensAfter(NamesEntity(InQuotes(kFirstEntity)) + NamesTheKey(),
                         ProbeKeyUnder(kFirstEntity)));
}

TEST(ProtectKeyKeyownerSyntax, ABareIdentifierIsOneWrittenThingToo) {
  EXPECT_TRUE(KeyBlockOpensAfter(NamesEntity(kIdentifierEntity) + NamesTheKey(),
                                 ProbeKeyUnder(kIdentifierEntity)));
}

TEST(ProtectKeyKeyownerSyntax, TheWholeOfASpaceBearingStringStandsInEffect) {
  EXPECT_TRUE(
      KeyBlockOpensAfter(NamesEntity(InQuotes("Acme Corp")) + NamesTheKey(),
                         ProbeKeyUnder("Acme Corp")));
}

TEST(ProtectKeyKeyownerSyntax, TheDataEntityDoesNotFillThePlaceLeftEmpty) {
  EXPECT_FALSE(KeyBlockOpensAfter(
      "`pragma protect data_keyowner=\"meridian-trust\"\n" + NamesTheKey(),
      ProbeKeyUnder(kFirstEntity)));
}

TEST(ProtectKeyKeyownerSyntax, AListLeavesTheEntityAlreadyNamed) {
  std::string src = NamesEntity(InQuotes(kFirstEntity));
  src += NamesEntity("(held_by=\"cerulean-vault\")");
  src += NamesTheKey();
  EXPECT_TRUE(KeyBlockOpensAfter(src, ProbeKeyUnder(kFirstEntity)));
}

TEST(ProtectKeyKeyownerSyntax, AListOnItsOwnNamesNoEntity) {
  constexpr std::string_view kList = "(held_by=\"cerulean-vault\")";
  EXPECT_FALSE(KeyBlockOpensAfter(NamesEntity(kList) + NamesTheKey(),
                                  ProbeKeyUnder(kList)));
}

TEST(ProtectKeyKeyownerSyntax, TheKeywordStandingAloneNamesNoEntity) {
  EXPECT_FALSE(
      KeyBlockOpensAfter("`pragma protect key_keyowner\n" + NamesTheKey(),
                         ProbeKeyUnder(kFirstEntity)));
}

TEST(ProtectKeyKeyownerSyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect key_keyowner =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

TEST(ProtectKeyKeyownerSyntax, ANameMerelyOpeningWithTheKeywordIsNotIt) {
  EXPECT_FALSE(KeyBlockOpensAfter(
      "`pragma protect key_keyowners=\"meridian-trust\"\n" + NamesTheKey(),
      ProbeKeyUnder(kFirstEntity)));
}

TEST(ProtectKeyKeyownerSyntax, TheEntityNamedDecidesWhichKeyIsReached) {
  std::string first = NamesEntity(InQuotes(kFirstEntity)) + NamesTheKey();
  std::string second = NamesEntity(InQuotes(kSecondEntity)) + NamesTheKey();
  EXPECT_TRUE(
      KeyBlockOpensAfter(first, ProbeKeyUnder(kFirstEntity, kSecondEntity)));
  EXPECT_FALSE(
      KeyBlockOpensAfter(second, ProbeKeyUnder(kFirstEntity, kSecondEntity)));
  EXPECT_TRUE(
      KeyBlockOpensAfter(second, ProbeKeyUnder(kSecondEntity, kFirstEntity)));
}

TEST(ProtectKeyKeyownerSyntax, AListLeavesTheKeyTheEntityNamedReaches) {
  std::string src = NamesEntity(InQuotes(kFirstEntity));
  src += NamesTheKey();
  src += NamesEntity("(held_by=\"cerulean-vault\")");
  EXPECT_TRUE(KeyBlockOpensAfter(src, ProbeKeyUnder(kFirstEntity)));
}

}  // namespace
