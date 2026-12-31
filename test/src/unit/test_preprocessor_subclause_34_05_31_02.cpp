#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_preprocessor.h"
#include "helpers_altered_digest.h"
#include "helpers_encrypting_run.h"
#include "helpers_keyword_probe.h"
#include "helpers_protect_region.h"
#include "helpers_reported_error.h"
#include "helpers_text_lines.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_digest.h"
#include "preprocessor/protect_digest_block.h"
#include "preprocessor/protect_encoding.h"
#include "preprocessor/protect_keywords.h"
#include "preprocessor/protect_processing.h"

using namespace delta;

namespace {

constexpr std::string_view kStatedDigest = "md5";

std::string Restores() { return "`pragma protect reset\n"; }

std::string ResetPragma() { return "`pragma reset protect\n"; }

constexpr std::string_view kResetExpression = "`pragma protect reset";

std::string Writes(std::string_view keyword, std::string_view value) {
  std::string written = "`pragma protect ";
  written.append(keyword).append("=\"").append(value).append("\"\n");
  return written;
}

std::string StatesFour() {
  std::string written = Writes(kDataKeyownerKeyword, kProbeOwner);
  written.append(Writes(kDataKeynameKeyword, kProbeKeyName));
  written.append(Writes("digest_method", kStatedDigest));
  written.append(Writes("key_method", "des-cbc"));
  return written;
}

bool TheDataNamesStand(const std::string& written) {
  KeywordProbe probe;
  probe.Read(written);
  return probe.ProbeOpens();
}

bool TheDigestMethodStands(const std::string& written) {
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  probe.Read(written);
  std::string envelope = DigestedStatingNoMethod(kStatedDigest);
  EXPECT_TRUE(probe.Opens(envelope)) << written;
  return !ReportsTheDigestAltered(probe.diag, envelope);
}

bool TheKeyMethodStands(const std::string& written) {
  KeywordProbe probe(HoldingTheProbeKeyAs(kProbeOwner, kProbeKeyName));
  probe.Read(written + ProbeKeyNames());
  return probe.Opens(KeyBlockUnderDesCbc());
}

std::string LeftInCleartext(const std::string& source, uint32_t opening_line) {
  return EncryptingRunThatReports(source, "", TheRegionsKey(),
                                  {RegionLeftUnencrypted(opening_line)});
}

void ExpectAllFourBack(const std::string& written) {
  KeywordProbe names;
  names.Read(written);
  EXPECT_TRUE(names.ProbeStaysSealed()) << written;
  EXPECT_FALSE(TheDigestMethodStands(written)) << written;
  KeywordProbe method(HoldingTheProbeKeyAs(kProbeOwner, kProbeKeyName));
  method.Read(written + ProbeKeyNames());
  EXPECT_TRUE(method.StaysSealed(KeyBlockUnderDesCbc())) << written;
}

bool AllFourStand(const std::string& written) {
  return TheDataNamesStand(written) && TheDigestMethodStands(written) &&
         TheKeyMethodStands(written);
}

TEST(ProtectResetDescription, EveryKeywordTheTextWroteStandsAtItsDefault) {
  ExpectAllFourBack(StatesFour() + Restores());
}

TEST(ProtectResetDescription, WithoutItThoseKeywordsAreStillStanding) {
  EXPECT_TRUE(AllFourStand(StatesFour()));
}

TEST(ProtectResetDescription, ItRestoresWhatTheResetPragmaDirectiveRestores) {
  ExpectAllFourBack(StatesFour() + ResetPragma());
}

TEST(ProtectResetDescription, AKeywordWrittenAfterItIsInEffect) {
  EXPECT_TRUE(AllFourStand(StatesFour() + Restores() + StatesFour()));
}

TEST(ProtectResetDescription, ADecryptionEnvelopeIsNeitherOpenedNorClosed) {
  ReadWithTheKeys reading(std::string(kBeginProtected) + Restores());
  EXPECT_EQ(reading.StillOpen(), 1U);
}

TEST(ProtectResetDescription, AnEnvelopeThisToolWroteDescribesNothingAfterIt) {
  std::string first = Encrypted(RegionWriting(""));
  std::string second = ReachesTheKey();
  second.append(kProbeDesign).append("\n");
  std::string unnamed =
      LeavingOutEvery(LeavingOutEvery(Encrypted(RegionAround(second)),
                                      "`pragma protect data_keyowner="),
                      "`pragma protect data_keyname=");
  KeywordProbe with_its_reset(ReadWithTheKeys::ConfigHoldingTheKeys());
  with_its_reset.Read(first);
  EXPECT_TRUE(with_its_reset.StaysSealed(unnamed));
  KeywordProbe without_it(ReadWithTheKeys::ConfigHoldingTheKeys());
  without_it.Read(LeavingOutEvery(first, kResetExpression));
  EXPECT_TRUE(without_it.Opens(unnamed));
}

TEST(ProtectResetDescription, ARegionAfterItReachesNoNameWrittenBeforeIt) {
  std::string source = ReachesTheKey();
  source.append(Restores()).append(RegionAround(kSealedDesign));
  EXPECT_FALSE(Holds(LeftInCleartext(source, 4), kBlockOpening));
}

TEST(ProtectResetDescription, WithoutItThoseNamesReachTheRegion) {
  std::string source = ReachesTheKey();
  source.append(RegionAround(kSealedDesign));
  EXPECT_TRUE(Holds(Encrypted(source), kBlockOpening));
}

TEST(ProtectResetDescription, ARegionsOwnNamesGoBackWhenItResetsAfterThem) {
  std::string inside = ReachesTheKey();
  inside.append(Restores()).append(kSealedDesign);
  EXPECT_FALSE(Holds(LeftInCleartext(RegionAround(inside), 1), kBlockOpening));
}

TEST(ProtectResetDescription, NamesWrittenAfterItInsideARegionReachTheKey) {
  std::string inside = Restores();
  inside.append(ReachesTheKey()).append(kSealedDesign);
  EXPECT_TRUE(Holds(Encrypted(RegionAround(inside)), kBlockOpening));
}

TEST(ProtectResetDescription, TheEnvelopeCarriesOnlyTheResetThatFollowsIt) {
  std::string inside = Restores();
  inside.append(ReachesTheKey()).append(kSealedDesign);
  EXPECT_EQ(TimesWritten(Encrypted(RegionAround(inside)), kResetExpression),
            1U);
}

TEST(ProtectResetDescription, TheRegionsOwnResetIsInTheBlockWithTheRest) {
  std::string inside = Restores();
  inside.append(ReachesTheKey()).append(kSealedDesign);
  EXPECT_TRUE(
      Holds(OpenedBlockOf(Encrypted(RegionAround(inside))), kResetExpression));
}

constexpr std::string_view kAnnouncingKeywords[] = {
    "key_public_key",  "key_block",         "data_decrypt_key",
    "data_public_key", "digest_public_key", "digest_decrypt_key",
    "data_block",
};

constexpr std::string_view kLineBeneath = "wire w;\n";

std::string AnnouncesThen(std::string_view keyword, std::string_view also) {
  std::string text = "`pragma protect begin_protected\n";
  text.append("`pragma protect ").append(keyword).append(also).append("\n");
  text.append(kLineBeneath);
  text.append("`pragma protect end_protected\n");
  return text;
}

constexpr std::string_view kHandedOverKey = "the-session-key-of-this-envelope";
constexpr std::string_view kBlockedDesign = "module handed_over_m; endmodule\n";

std::string HandsOverTheKey() {
  std::string text = "`pragma protect data_decrypt_key\n";
  text.append(EncodeProtectBlock(kHandedOverKey, DefaultProtectEncoding()));
  text.append("\n");
  return text;
}

std::string SealedUnderTheHandedOverKey(std::string_view between) {
  std::string text = "`pragma protect begin_protected\n";
  text.append(HandsOverTheKey()).append(between);
  text.append("`pragma protect data_block\n");
  text.append(EncryptProtectedRegion(kBlockedDesign, kHandedOverKey));
  text.append("\n`pragma protect end_protected\n");
  return text;
}

TEST(ProtectResetDescription, EveryAnnouncementAwaitingItsLineIsDropped) {
  for (std::string_view keyword : kAnnouncingKeywords) {
    PreprocFixture f;
    std::string read = Preprocess(AnnouncesThen(keyword, ", reset"), f);
    EXPECT_TRUE(Holds(read, kLineBeneath)) << keyword << " left: " << read;
  }
}

TEST(ProtectResetDescription, WithoutItEachAnnouncementTakesTheLineBeneathIt) {
  for (std::string_view keyword : kAnnouncingKeywords) {
    PreprocFixture f;
    std::string read = Preprocess(AnnouncesThen(keyword, ""), f);
    EXPECT_FALSE(Holds(read, kLineBeneath)) << keyword << " left: " << read;
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "protect pragma value is not written in the encoding in effect", 3,
        "34.5.9.2"))
        << keyword;
  }
}

TEST(ProtectResetDescription, TheSessionKeyTheTextHandedOverGoesBackToo) {
  PreprocFixture f;
  std::string read =
      Preprocess(SealedUnderTheHandedOverKey("`pragma protect reset\n"), f);
  EXPECT_FALSE(Holds(read, kBlockedDesign)) << read;
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "protect pragma data block cannot be decrypted with the key supplied", 6,
      "34.3.2"));
}

TEST(ProtectResetDescription, WithoutItThatSessionKeyOpensTheBlock) {
  PreprocFixture f;
  std::string read = Preprocess(SealedUnderTheHandedOverKey(""), f);
  EXPECT_TRUE(Holds(read, kBlockedDesign)) << read;
}

constexpr std::string_view kDigestSessionKey = "unseals-the-digest-of-this-one";
constexpr std::string_view kDataBlockKey = "opens-the-data-of-this-one";

constexpr std::string_view kVouchedDesign = "module vouched_m; endmodule\n";

std::string VouchedFor(std::string_view between,
                       std::string_view sealed_under) {
  ProtectEncoding encoding = DefaultProtectEncoding();
  std::string text = "`pragma protect begin_protected\n";
  text.append("`pragma protect digest_decrypt_key\n");
  text.append(EncodeProtectBlock(kDigestSessionKey, encoding)).append("\n");
  text.append(between);
  text.append("`pragma protect data_block\n");
  text.append(EncryptProtectedRegion(kVouchedDesign, kDataBlockKey));
  text.append("\n");
  ProtectDigestBlockPolicy policy;
  policy.requested = true;
  policy.method = std::string(kDefaultDigestMethod);
  policy.key = std::string(sealed_under);
  text.append(ProtectDigestBlockDirectives(kVouchedDesign, policy, encoding));
  text.append("`pragma protect end_protected\n");
  return text;
}

struct ReadHoldingTheBlockKey {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Preprocessor pp;
  std::string text;

  explicit ReadHoldingTheBlockKey(const std::string& src)
      : pp(mgr, diag, TheBlockKeyOnly()) {
    text = pp.Preprocess(mgr.AddFile("<test>", src));
  }

  static PreprocConfig TheBlockKeyOnly() {
    PreprocConfig config;
    config.protect_key = std::string(kDataBlockKey);
    return config;
  }
};

void ExpectTheDigestCheckedUnder(std::string_view between,
                                 std::string_view sealed_under) {
  std::string envelope = VouchedFor(between, sealed_under);
  ReadHoldingTheBlockKey run(envelope);
  EXPECT_TRUE(Holds(run.text, kVouchedDesign)) << run.text;
  EXPECT_FALSE(ReportsAnAlteredDigest(run.diag)) << envelope;
  std::string altered = WithItsLastDigestAltered(envelope, sealed_under);
  ReadHoldingTheBlockKey altered_run(altered);
  EXPECT_TRUE(ReportsTheLastDigestAltered(altered_run.diag, altered));
}

TEST(ProtectResetDescription, TheDigestSessionKeyGoesBackToo) {
  ExpectTheDigestCheckedUnder("`pragma protect reset\n", kDataBlockKey);
}

TEST(ProtectResetDescription, WithoutItThatDigestKeyOpensTheDigest) {
  ExpectTheDigestCheckedUnder("", kDigestSessionKey);
}

TEST(ProtectResetDescription, TheResetPragmasTakeTheNamesAwayWhenEncrypting) {
  for (std::string_view reset :
       {"`pragma reset protect\n", "`pragma resetall\n"}) {
    std::string source = ReachesTheKey();
    source.append(reset).append(RegionAround(kSealedDesign));
    EXPECT_FALSE(Holds(LeftInCleartext(source, 4), kBlockOpening)) << reset;
  }
}

TEST(ProtectResetDescription, AResetPragmaNamingAnotherPragmaLeavesTheNames) {
  std::string source = ReachesTheKey();
  source.append("`pragma reset vendor_option\n")
      .append(RegionAround(kSealedDesign));
  EXPECT_TRUE(Holds(Encrypted(source), kBlockOpening));
}

TEST(ProtectResetDescription, AResetUndoesOnlyWhatItsDirectiveWroteAheadOfIt) {
  std::string names = "data_keyowner=\"";
  names.append(kKeyOwner).append("\", data_keyname=\"");
  names.append(kKeyName).append("\"");
  std::string after = "`pragma protect " + names + ", reset\n";
  EXPECT_FALSE(Holds(LeftInCleartext(after + RegionAround(kSealedDesign), 2),
                     kBlockOpening));
  std::string ahead = "`pragma protect reset, " + names + "\n";
  EXPECT_TRUE(
      Holds(Encrypted(ahead + RegionAround(kSealedDesign)), kBlockOpening));
}

TEST(ProtectResetDescription, AResetWrittenWithAValueResetsNothing) {
  std::string names = "data_keyowner=\"";
  names.append(kKeyOwner).append("\", data_keyname=\"");
  names.append(kKeyName).append("\"");
  std::string valued = "`pragma protect " + names + ", reset=\"all\"\n";
  EXPECT_TRUE(
      Holds(Encrypted(valued + RegionAround(kSealedDesign)), kBlockOpening));
}

TEST(ProtectResetDescription, AResetPragmaListingNoKeywordLeavesTheNames) {
  for (std::string_view reset :
       {"`pragma reset =protect\n", "`pragma reset (protect\n"}) {
    std::string source = ReachesTheKey();
    source.append(reset).append(RegionAround(kSealedDesign));
    EXPECT_TRUE(Holds(Encrypted(source), kBlockOpening)) << reset;
  }
}

}  // namespace
