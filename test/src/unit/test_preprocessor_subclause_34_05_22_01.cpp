#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_preprocessor.h"
#include "fixture_protect_encoding.h"
#include "helpers_altered_digest.h"
#include "helpers_reported_error.h"
#include "helpers_text_lines.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

struct ProtectDigestBlockSyntaxTest : ::testing::Test {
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

TEST_F(ProtectDigestBlockSyntaxTest, PragmaProtectDigestBlockConsumed) {
  auto result = Preprocess("`pragma protect digest_block\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
}

TEST_F(ProtectDigestBlockSyntaxTest,
       DigestBlockDirectiveStrippedSurroundingTextKept) {
  auto result =
      Preprocess("module m;\n`pragma protect digest_block\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

std::string Announcing(std::string envelope, std::string_view announced) {
  size_t at = envelope.rfind(kDigestBlockLine);
  EXPECT_NE(at, std::string::npos) << envelope;
  if (at == std::string::npos) return envelope;
  envelope.replace(at, kDigestBlockLine.size(), announced);
  return envelope;
}

std::string AlteredEnvelopeAnnouncing(std::string_view announced) {
  return Announcing(WithItsLastDigestAltered(EnvelopeAround(kDigestBlockLine),
                                             kEncodingExchangeKey),
                    announced);
}

struct ReadEnvelope {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Preprocessor pp{mgr, diag, HoldingTheKey()};
  std::string text;

  explicit ReadEnvelope(const std::string& src) {
    text = pp.Preprocess(mgr.AddFile("<test>", src));
  }
};

::testing::AssertionResult ReportsTheDigestBeneathAltered(
    std::string_view announced) {
  std::string envelope = AlteredEnvelopeAnnouncing(announced);
  ReadEnvelope run(envelope);
  return ReportsTheDigestAlteredAt(run.diag,
                                   LineHolding(envelope, announced) + 1);
}

bool ChecksTheLineBeneath(std::string_view announced) {
  ReadEnvelope run(AlteredEnvelopeAnnouncing(announced));
  return ReportsAnAlteredDigest(run.diag);
}

TEST(ProtectDigestBlockSyntax, TheKeywordSpeaksForTheLineBeneathIt) {
  ReadEnvelope run(EnvelopeAround(kDigestBlockLine));
  EXPECT_FALSE(run.diag.HasErrors()) << run.text;
  EXPECT_TRUE(ReportsTheDigestBeneathAltered(kDigestBlockLine));
}

TEST(ProtectDigestBlockSyntax, TheKeywordCarryingAValueSpeaksForNoLine) {
  EXPECT_FALSE(ChecksTheLineBeneath(
      "`pragma protect digest_block=\"a-value-of-its-own\"\n"));
}

TEST(ProtectDigestBlockSyntax, AListAgainstTheKeywordSpeaksForNoLine) {
  EXPECT_FALSE(
      ChecksTheLineBeneath("`pragma protect digest_block=(bytes=\"20\")\n"));
}

TEST(ProtectDigestBlockSyntax, ANameMerelyOpeningWithTheKeywordIsNotIt) {
  EXPECT_FALSE(
      ChecksTheLineBeneath("`pragma protect digest_block_of_theirs\n"));
}

TEST(ProtectDigestBlockSyntax, TheKeywordStandsAloneAmongOtherExpressions) {
  constexpr std::string_view kBeside =
      "`pragma protect comment=\"stands beside it\", digest_block\n";
  ReadEnvelope run(Announcing(EnvelopeAround(kDigestBlockLine), kBeside));
  EXPECT_FALSE(ReportsAnAlteredDigest(run.diag)) << run.text;
  EXPECT_TRUE(ReportsTheDigestBeneathAltered(kBeside));
}

TEST(ProtectDigestBlockSyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect digest_block =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

TEST(ProtectDigestBlockSyntax, TheKeywordStandingAloneAsksForADigest) {
  EXPECT_TRUE(Holds(EnvelopeAround(kDigestBlockLine), kDigestBlockLine));
}

TEST(ProtectDigestBlockSyntax, ARegionAskingForNoDigestGetsNone) {
  EXPECT_FALSE(Holds(EnvelopeAround(""), kDigestBlockLine));
}

TEST(ProtectDigestBlockSyntax,
     TheSpellingDecidesWhatIsAnnouncedNotWhatIsAsked) {
  std::string envelope =
      EnvelopeAround("`pragma protect digest_block=\"a-value-of-its-own\"\n");
  EXPECT_TRUE(Holds(envelope, kDigestBlockLine)) << envelope;
}

}  // namespace
