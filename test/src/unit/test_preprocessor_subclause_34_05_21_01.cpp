#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_preprocessor.h"
#include "helpers_keyword_probe.h"
#include "helpers_protect_keyword_value.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_digest.h"

using namespace delta;

struct ProtectDigestMethodSyntaxTest : ::testing::Test {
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

TEST_F(ProtectDigestMethodSyntaxTest, PragmaProtectDigestMethodConsumed) {
  auto result = Preprocess("`pragma protect digest_method = \"sha256\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("sha256"), std::string::npos);
}

TEST_F(ProtectDigestMethodSyntaxTest,
       DigestMethodDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect digest_method = \"sha256\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

TEST_F(ProtectDigestMethodSyntaxTest,
       DigestMethodStringArgumentWithSpacesConsumed) {
  auto result =
      Preprocess("`pragma protect digest_method = \"sha 512 variant\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("sha 512 variant"), std::string::npos);
}

constexpr std::string_view kStatedMethod = kMd5DigestMethod;
static_assert(kStatedMethod != kDefaultDigestMethod,
              "a case stating the identifier the default already supplies "
              "passes whether the expression was read or not");

std::string StatesMethod(std::string_view value) {
  std::string directive = "`pragma protect digest_method=";
  directive.append(value).append("\n");
  return directive;
}

std::string DigestedUnderTheDefault() { return DigestedProbeEnvelope(""); }

std::string DigestedUnderTheStatedStatingNone() {
  return LeavingOutEvery(
      DigestedProbeEnvelope(StatesMethod(InQuotes(kStatedMethod))),
      "`pragma protect digest_method=");
}

void ExpectTheDigestsToDisagree(const std::string& src,
                                const std::string& envelope) {
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  probe.Read(src);
  EXPECT_TRUE(probe.Opens(envelope)) << src;
  EXPECT_TRUE(ReportsTheDigestAltered(probe.diag, envelope)) << src;
}

TEST(ProtectDigestMethodSyntax, TheStringAgainstTheKeywordStatesTheAlgorithm) {
  ExpectTheDigestsToDisagree(StatesMethod(InQuotes(kStatedMethod)),
                             DigestedUnderTheDefault());
}

TEST(ProtectDigestMethodSyntax, ABareIdentifierIsOneWrittenThingToo) {
  ExpectTheDigestsToDisagree(StatesMethod(kStatedMethod),
                             DigestedUnderTheDefault());
}

TEST(ProtectDigestMethodSyntax, TheWholeOfASpaceBearingStringIsReadUnreported) {
  KeywordProbe probe(StatesMethod(InQuotes("sha 512 variant")));
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_EQ(probe.text.find("sha 512 variant"), std::string::npos)
      << probe.text;
}

TEST(ProtectDigestMethodSyntax, AListLeavesTheAlgorithmAlreadyStated) {
  std::string src = StatesMethod(InQuotes(kStatedMethod));
  src += StatesMethod("(rounds=\"64\")");
  ExpectTheDigestsToDisagree(src, DigestedUnderTheDefault());
}

TEST(ProtectDigestMethodSyntax, AListOnItsOwnStatesNoAlgorithm) {
  ExpectTheDigestsToDisagree(StatesMethod("(rounds=\"64\")"),
                             DigestedUnderTheStatedStatingNone());
}

TEST(ProtectDigestMethodSyntax, TheKeywordStandingAloneStatesNoAlgorithm) {
  ExpectTheDigestsToDisagree("`pragma protect digest_method\n",
                             DigestedUnderTheStatedStatingNone());
}

TEST(ProtectDigestMethodSyntax, AnEmptyStringStatesNoAlgorithm) {
  ExpectTheDigestsToDisagree(StatesMethod("\"\""),
                             DigestedUnderTheStatedStatingNone());
}

TEST(ProtectDigestMethodSyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect digest_method =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

TEST(ProtectDigestMethodSyntax, ANameMerelyOpeningWithTheKeywordIsNotIt) {
  std::string src = "`pragma protect digest_method_of_theirs=";
  src.append(InQuotes(kStatedMethod)).append("\n");
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  probe.Read(src);
  EXPECT_TRUE(probe.Opens(DigestedUnderTheDefault()));
  EXPECT_FALSE(probe.diag.HasErrors());
}

}  // namespace
