#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "helpers_altered_digest.h"
#include "helpers_encrypting_run.h"
#include "helpers_keyword_probe.h"
#include "helpers_protect_block_lines.h"
#include "helpers_text_lines.h"
#include "preprocessor/protect_des.h"
#include "preprocessor/protect_digest_algorithms.h"
#include "preprocessor/protect_encoding.h"
#include "preprocessor/protect_envelope_output.h"
#include "preprocessor/protect_processing.h"

using namespace delta;

namespace {

std::string StatesDataMethod(std::string_view value) {
  std::string text = "`pragma protect data_method=\"";
  text.append(value).append("\"\n");
  return text;
}

std::string StatesDigestKeyMethod(std::string_view value) {
  std::string text = "`pragma protect digest_key_method=\"";
  text.append(value).append("\"\n");
  return text;
}

void ExpectTheAlterationFound(const std::string& src,
                              const std::string& envelope) {
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  probe.Read(src);
  EXPECT_TRUE(probe.Opens(envelope)) << src;
  EXPECT_TRUE(ReportsTheDigestAltered(probe.diag, envelope)) << src;
}

std::string SealedUnderDesCbcByTheDataCipher() {
  return AlteredDigestEnvelope(StatesDataMethod("des-cbc"), "des-cbc");
}

TEST(ProtectDigestKeyMethodDescription, TheStatedAlgorithmStandsInEffect) {
  ExpectTheAlterationFound(
      "", AlteredDigestEnvelope(StatesDigestKeyMethod("des-cbc"), "des-cbc"));
}

TEST(ProtectDigestKeyMethodDescription, TheDataCipherFillsThePlaceLeftEmpty) {
  ExpectTheAlterationFound("", SealedUnderDesCbcByTheDataCipher());
}

TEST(ProtectDigestKeyMethodDescription, AnEmptyStringLeavesThePlaceEmpty) {
  ExpectTheAlterationFound(StatesDigestKeyMethod(""),
                           SealedUnderDesCbcByTheDataCipher());
}

TEST(ProtectDigestKeyMethodDescription,
     TheDataCipherDoesNotDisplaceAStatedOne) {
  ExpectTheAlterationFound(
      "", AlteredDigestEnvelope(
              StatesDataMethod("des-cbc") + StatesDigestKeyMethod(kDataMethod),
              kDataMethod));
}

TEST(ProtectDigestKeyMethodDescription, StatingNeitherLeavesNoCipher) {
  std::string envelope = LeavingOutEvery(
      LeavingOutEvery(
          AlteredDigestEnvelope(StatesDigestKeyMethod("des-cbc"), "des-cbc"),
          "`pragma protect digest_key_method="),
      "`pragma protect data_method=");
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  probe.Opens(envelope);
  EXPECT_FALSE(probe.diag.HasErrors()) << envelope;
}

constexpr std::string_view kSealedCore = "module ferrite_m; endmodule\n";

constexpr std::string_view kAuthorsExchangeKey = "the-authors-own-exchange-key";

constexpr std::string_view kTabulatedCipher = "twofish192-cbc";

constexpr std::string_view kCipherList = "(mode=\"ofb\", rounds=\"16\")";

std::string StatesDigestKeyMethodAsSpelled(std::string_view value) {
  std::string text = "`pragma protect digest_key_method=";
  text.append(value).append("\n");
  return text;
}

std::string EnvelopeStating(const std::string& described) {
  std::string region = "`pragma protect begin\n";
  region.append(described).append(kSealedCore);
  region.append("`pragma protect end\n");
  std::string envelope = EncryptingRun(region, kAuthorsExchangeKey);
  EXPECT_FALSE(Holds(envelope, kSealedCore)) << envelope;
  EXPECT_FALSE(Holds(envelope, "key_block")) << envelope;
  return envelope;
}

TEST(ProtectDigestKeyMethodEncryptionOutput, AListNamesNoCipherOnTheEnvelope) {
  EXPECT_FALSE(
      Holds(EnvelopeStating(StatesDigestKeyMethodAsSpelled(kCipherList)),
            "digest_key_method"));
}

TEST(ProtectDigestKeyMethodEncryptionOutput,
     AStringNamesTheCipherTheEnvelopeStates) {
  EXPECT_TRUE(Holds(EnvelopeStating(StatesDigestKeyMethod(kTabulatedCipher)),
                    StatesDigestKeyMethod(kTabulatedCipher)));
}

TEST(ProtectDigestKeyMethodEncryptionOutput,
     AListLeavesTheStringBeforeItStanding) {
  std::string envelope =
      EnvelopeStating(StatesDigestKeyMethod(kTabulatedCipher) +
                      StatesDigestKeyMethodAsSpelled(kCipherList));
  EXPECT_TRUE(Holds(envelope, StatesDigestKeyMethod(kTabulatedCipher)))
      << envelope;
  EXPECT_FALSE(Holds(envelope, kCipherList)) << envelope;
}

constexpr std::string_view kDigestBlockLine = "`pragma protect digest_block\n";
constexpr std::string_view kDataBlockLine = "`pragma protect data_block\n";

std::string BlockBytesAfter(std::string_view envelope,
                            std::string_view opening) {
  std::string bytes;
  EXPECT_TRUE(ProtectBlockBytesAfter(envelope, opening, kBlockEnctype, &bytes))
      << envelope;
  return bytes;
}

std::string DesKeyOfTheExchangeKey() {
  std::string input(kAuthorsExchangeKey);
  input.append(4, '\0');
  return Sha1Digest(input).substr(0, kDesKeyBytes);
}

bool OpensUnderDesCbc(std::string_view bytes, std::string* digest) {
  if (bytes.size() <= kDesBlockBytes) return false;
  return DesCbcDecrypt(bytes.substr(kDesBlockBytes), DesKeyOfTheExchangeKey(),
                       bytes.substr(0, kDesBlockBytes), digest);
}

std::string SealedWithADigest(const std::string& described) {
  std::string region(described);
  region.append("`pragma protect begin\n");
  region.append(kDigestBlockLine).append(kSealedCore);
  region.append("`pragma protect end\n");
  std::string envelope = EncryptingRun(region, kAuthorsExchangeKey);
  EXPECT_FALSE(Holds(envelope, kSealedCore)) << envelope;
  return envelope;
}

std::string DigestOfTheSealedText(std::string_view envelope) {
  std::string cleartext;
  EXPECT_TRUE(DecryptProtectedBlock(BlockBytesAfter(envelope, kDataBlockLine),
                                    kAuthorsExchangeKey, &cleartext,
                                    kDataMethod))
      << envelope;
  EXPECT_TRUE(Holds(cleartext, kSealedCore)) << cleartext;
  return Sha1Digest(cleartext);
}

void ExpectTheDigestUnderDesCbcAlone(std::string_view envelope) {
  std::string bytes = BlockBytesAfter(envelope, kDigestBlockLine);
  std::string digest;
  ASSERT_TRUE(OpensUnderDesCbc(bytes, &digest)) << envelope;
  EXPECT_EQ(digest, DigestOfTheSealedText(envelope)) << envelope;
  std::string under_stream;
  EXPECT_FALSE(DecryptProtectedBlock(bytes, kAuthorsExchangeKey, &under_stream,
                                     kDataMethod) &&
               under_stream == digest)
      << envelope;
}

TEST(ProtectDigestKeyMethodEncryptionInput,
     AStatedDesCbcSealsTheDigestUnderItBesideTheStreamCipher) {
  ExpectTheDigestUnderDesCbcAlone(SealedWithADigest(
      StatesDigestKeyMethod("des-cbc") + StatesDataMethod(kDataMethod)));
}

TEST(ProtectDigestKeyMethodEncryptionInput,
     AStatedDesCbcSealsTheDigestUnderItWithNoDataCipherStated) {
  ExpectTheDigestUnderDesCbcAlone(
      SealedWithADigest(StatesDigestKeyMethod("des-cbc")));
}

TEST(ProtectDigestKeyMethodEncryptionInput,
     AStatedStreamCipherSealsTheDigestUnderItBesideDesCbc) {
  std::string envelope = SealedWithADigest(StatesDigestKeyMethod(kDataMethod) +
                                           StatesDataMethod("des-cbc"));
  std::string bytes = BlockBytesAfter(envelope, kDigestBlockLine);
  std::string under_stream;
  ASSERT_TRUE(DecryptProtectedBlock(bytes, kAuthorsExchangeKey, &under_stream,
                                    kDataMethod))
      << envelope;
  std::string cleartext;
  ASSERT_TRUE(DecryptProtectedBlock(BlockBytesAfter(envelope, kDataBlockLine),
                                    kAuthorsExchangeKey, &cleartext, "des-cbc"))
      << envelope;
  EXPECT_EQ(under_stream, Sha1Digest(cleartext)) << envelope;
  std::string under_des;
  EXPECT_FALSE(OpensUnderDesCbc(bytes, &under_des) && under_des == under_stream)
      << envelope;
}

std::string WithADigestSealedElsewhereUnderDesCbc(const std::string& envelope,
                                                  const std::string& digest) {
  const std::string kIv = "\x3c\xa1\x07\xe9\x52\x8d\x14\xf6";
  std::string sealed = kIv;
  sealed.append(DesCbcEncrypt(digest, DesKeyOfTheExchangeKey(), kIv));
  std::string rebuilt =
      WithProtectBlockBytes(envelope, kDigestBlockLine, sealed, kBlockEnctype);
  EXPECT_NE(rebuilt, envelope);
  return rebuilt;
}

std::string WithADigestSealedElsewhereUnderDesCbc(const std::string& envelope) {
  return WithADigestSealedElsewhereUnderDesCbc(envelope,
                                               DigestOfTheSealedText(envelope));
}

std::string WithAnAlteredDigestSealedElsewhereUnderDesCbc(
    const std::string& envelope) {
  std::string digest = DigestOfTheSealedText(envelope);
  digest[0] = static_cast<char>(static_cast<unsigned char>(digest[0]) ^ 1U);
  return WithADigestSealedElsewhereUnderDesCbc(envelope, digest);
}

struct ReadUnderTheExchangeKey : ReadUnderTheKey {
  explicit ReadUnderTheExchangeKey(const std::string& envelope)
      : ReadUnderTheKey(envelope, kAuthorsExchangeKey) {
    EXPECT_TRUE(Holds(kSealedCore)) << text;
  }
};

std::string StatesDesCbcForTheDigest() {
  return SealedWithADigest(StatesDigestKeyMethod("des-cbc") +
                           StatesDataMethod(kDataMethod));
}

TEST(ProtectDigestKeyMethodDecryptionInput,
     ADigestSealedElsewhereUnderTheStatedDesCbcMatches) {
  std::string envelope =
      WithADigestSealedElsewhereUnderDesCbc(StatesDesCbcForTheDigest());
  ReadUnderTheExchangeKey run(envelope);
  EXPECT_FALSE(ReportsAnAlteredDigest(run.diag)) << envelope;
  std::string altered =
      WithAnAlteredDigestSealedElsewhereUnderDesCbc(StatesDesCbcForTheDigest());
  ReadUnderTheExchangeKey altered_run(altered);
  EXPECT_TRUE(ReportsTheLastDigestAltered(altered_run.diag, altered));
}

TEST(
    ProtectDigestKeyMethodDecryptionInput,
    DISABLED_ADesCbcDigestUnderAnEnvelopeStatingTheStreamCipherIsFoundAltered) {
  std::string envelope =
      WithADigestSealedElsewhereUnderDesCbc(StatesDesCbcForTheDigest());
  std::string stated = StatesDigestKeyMethod("des-cbc");
  size_t at = envelope.find(stated, envelope.find("begin_protected"));
  ASSERT_NE(at, std::string::npos) << envelope;
  envelope.replace(at, stated.size(), StatesDigestKeyMethod(kDataMethod));
  ReadUnderTheExchangeKey run(envelope);
  EXPECT_TRUE(ReportsTheLastDigestAltered(run.diag, envelope));
}

}  // namespace
