#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_preprocessor.h"
#include "helpers_encrypting_run.h"
#include "helpers_keyword_probe.h"
#include "helpers_protect_keys.h"
#include "helpers_protect_keyword_value.h"
#include "helpers_reported_error.h"
#include "helpers_text_lines.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

struct ProtectKeyMethodSyntaxTest : ::testing::Test {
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

TEST_F(ProtectKeyMethodSyntaxTest, PragmaProtectKeyMethodConsumed) {
  auto result = Preprocess("`pragma protect key_method = \"rsa\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("rsa"), std::string::npos);
}

TEST_F(ProtectKeyMethodSyntaxTest,
       KeyMethodDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect key_method = \"rsa\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

constexpr std::string_view kStated = "des-cbc";

constexpr std::string_view kIdentifierStated = "rsa";

std::string StatesMethod(std::string_view value) {
  std::string directive = "`pragma protect key_method=";
  directive.append(value).append("\n");
  return directive;
}

constexpr std::string_view kSealedDesign = "module sealed_m; endmodule\n";

std::string KeyNames() {
  std::string names = "`pragma protect key_keyowner=\"";
  names.append(kProbeOwner).append("\", key_keyname=\"");
  names.append(kProbeKeyName).append("\"\n");
  return names;
}

std::string KeyBlockUnderDesCbc() {
  return LeavingOutEvery(KeyBlockProbeEnvelope(StatesMethod(InQuotes(kStated))),
                         "`pragma protect key_method=");
}

bool DesCbcKeyBlockOpensAfter(const std::string& described) {
  KeywordProbe probe(HoldingTheProbeKeyAs(kProbeOwner, kProbeKeyName));
  probe.Read(KeyNames() + described);
  EXPECT_FALSE(probe.diag.HasErrors()) << described;
  return probe.Opens(KeyBlockUnderDesCbc());
}

void ExpectDesCbcInEffectAfter(const std::string& described) {
  EXPECT_TRUE(DesCbcKeyBlockOpensAfter(described)) << described;
}

void ExpectNoAlgorithmInEffectAfter(const std::string& described) {
  EXPECT_FALSE(DesCbcKeyBlockOpensAfter(described)) << described;
  EXPECT_TRUE(
      DesCbcKeyBlockOpensAfter(described + StatesMethod(InQuotes(kStated))))
      << described;
}

constexpr std::string_view kBlockProvider = "orrery-labs";
constexpr std::string_view kBlockKeyName = "wrapping-2029";
constexpr std::string_view kBlockProviderKey = "orrery-labs-wrapping-key";

ProtectKeyList TheBlockProvidersKey() {
  ProtectKeyList keys;
  keys.Add(KeyOf(kBlockProvider, kBlockKeyName, kBlockProviderKey));
  return keys;
}

std::string SignedRegionStating(const std::string& described) {
  std::string region = "`pragma protect begin\n";
  region.append("`pragma protect key_keyowner=\"")
      .append(kBlockProvider)
      .append("\"\n");
  region.append("`pragma protect key_keyname=\"")
      .append(kBlockKeyName)
      .append("\"\n");
  region.append("`pragma protect data_keyname=\"design-2029\"\n");
  region.append(described).append(kSealedDesign);
  region.append("`pragma protect end\n");
  return region;
}

TEST(ProtectKeyMethodSyntax, TheStringAgainstTheKeywordStatesTheAlgorithm) {
  ExpectDesCbcInEffectAfter(StatesMethod(InQuotes(kStated)));
}

TEST(ProtectKeyMethodSyntax, ABareIdentifierDisplacesTheAlgorithmBefore) {
  ExpectNoAlgorithmInEffectAfter(StatesMethod(InQuotes(kStated)) +
                                 StatesMethod(kIdentifierStated));
}

TEST(ProtectKeyMethodSyntax, ASpaceBearingStringDisplacesTheAlgorithmBefore) {
  ExpectNoAlgorithmInEffectAfter(StatesMethod(InQuotes(kStated)) +
                                 StatesMethod(InQuotes("des cbc variant")));
}

TEST(ProtectKeyMethodSyntax, TheDataCipherDoesNotFillThePlaceLeftEmpty) {
  ExpectNoAlgorithmInEffectAfter("`pragma protect data_method=\"des-cbc\"\n");
}

TEST(ProtectKeyMethodSyntax, AListLeavesTheAlgorithmAlreadyStated) {
  ExpectDesCbcInEffectAfter(StatesMethod(InQuotes(kStated)) +
                            StatesMethod("(padding=\"pss\")"));
}

TEST(ProtectKeyMethodSyntax, AListOnItsOwnStatesNoAlgorithm) {
  ExpectNoAlgorithmInEffectAfter(StatesMethod("(padding=\"pss\")"));
}

TEST(ProtectKeyMethodSyntax, TheKeywordStandingAloneStatesNoAlgorithm) {
  ExpectNoAlgorithmInEffectAfter("`pragma protect key_method\n");
}

TEST(ProtectKeyMethodSyntax, AnEmptyStringStatesNoAlgorithm) {
  ExpectNoAlgorithmInEffectAfter(StatesMethod("\"\""));
}

TEST(ProtectKeyMethodSyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect key_method =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

TEST(ProtectKeyMethodSyntax, ANameMerelyOpeningWithTheKeywordIsNotIt) {
  ExpectNoAlgorithmInEffectAfter("`pragma protect key_methods=\"des-cbc\"\n");
}

TEST(ProtectKeyMethodSyntax, TheAlgorithmStatedInThatSpellingIsHonoured) {
  SourceManager mgr;
  DiagEngine diag{mgr};
  std::string src = SignedRegionStating(StatesMethod(InQuotes(kStated)));
  std::string envelope = EncryptingRun(src, {}, TheBlockProvidersKey(), &diag,
                                       mgr.AddFile("<test>", src));
  EXPECT_FALSE(diag.HasErrors()) << envelope;
  EXPECT_FALSE(Holds(envelope, kSealedDesign)) << envelope;
  std::string stated = "`pragma protect key_method=\"";
  stated.append(kStated).append("\"");
  EXPECT_TRUE(Holds(envelope, stated)) << envelope;
}

TEST(ProtectKeyMethodSyntax, AListAsksForNoAlgorithmAndIsRefusedNothing) {
  SourceManager mgr;
  DiagEngine diag{mgr};
  std::string src = SignedRegionStating(StatesMethod("(padding=\"pss\")"));
  EncryptingRun(src, {}, TheBlockProvidersKey(), &diag,
                mgr.AddFile("<test>", src));
  EXPECT_FALSE(diag.HasErrors());
}

}  // namespace
