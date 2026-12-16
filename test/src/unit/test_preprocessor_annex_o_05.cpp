#include <gtest/gtest.h>

#include <cstddef>
#include <initializer_list>
#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_encrypting_run.h"
#include "helpers_protect_directives.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_encoding.h"
#include "preprocessor/protect_keywords.h"
#include "preprocessor/protect_processing.h"

using namespace delta;

namespace {

struct Recipient {
  std::string_view owner;
  std::string_view key_name;
  std::string_view key;
};
constexpr Recipient kVendor = {"orion-eda", "orion-2026",
                               "orion-recipient-key"};
constexpr Recipient kUser = {"vega-systems", "vega-2026", "vega-recipient-key"};

constexpr std::string_view kDesign = "  initial result = 42;\n";
constexpr std::string_view kSymmetricKeyName = "design-session-2026";

constexpr std::string_view kKeyBlockAnnouncement =
    "`pragma protect key_block\n";

bool Holds(std::string_view text, std::string_view needle) {
  return text.find(needle) != std::string_view::npos;
}

size_t Count(std::string_view text, std::string_view needle) {
  size_t count = 0;
  for (size_t pos = text.find(needle); pos != std::string_view::npos;
       pos = text.find(needle, pos + needle.size())) {
    ++count;
  }
  return count;
}

ProtectKeyList Keys(std::initializer_list<Recipient> recipients) {
  ProtectKeyList keys;
  for (const Recipient& r : recipients) {
    keys.Add(
        {std::string(r.owner), std::string(r.key_name), std::string(r.key)});
  }
  return keys;
}

std::string TheSendersInput() {
  std::string src = "`pragma protect begin\n";
  for (const Recipient& r : {kVendor, kUser}) {
    src += "`pragma protect key_keyowner=\"";
    src.append(r.owner).append("\"\n");
    src += "`pragma protect data_keyname=\"";
    src.append(kSymmetricKeyName).append("\"\n");
    src += "`pragma protect key_keyname=\"";
    src.append(r.key_name).append("\"\n");
  }
  src.append(kDesign);
  src += "`pragma protect end\n";
  return src;
}

std::string TheEnvelope() {
  return EncryptingRun(TheSendersInput(), "", Keys({kVendor, kUser}));
}

std::string Produced(const std::string& envelope, const ProtectKeyList& keys) {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  PreprocConfig config;
  config.protect_keys = keys;
  Preprocessor pp(mgr, diag, config);
  return pp.Preprocess(mgr.AddFile("<envelope>", envelope));
}

std::string FirstKeyBlockBuffer(const std::string& envelope,
                                std::string_view key) {
  size_t at = envelope.find(kKeyBlockAnnouncement);
  if (at == std::string::npos) return "";
  size_t from = at + kKeyBlockAnnouncement.size();
  std::string line = envelope.substr(from, envelope.find('\n', from) - from);
  std::string block;
  if (!DecodeProtectBlock(line, DefaultProtectEncoding().enctype, &block)) {
    return "";
  }
  std::string buffer;
  if (!DecryptProtectedBlock(block, key, &buffer)) return "";
  return buffer;
}

TEST(DigitalEnvelopes, EachRecipientOpensTheOneEnvelopeWithItsOwnKey) {
  std::string envelope = TheEnvelope();
  EXPECT_EQ(Count(envelope, kKeyBlockAnnouncement), 2u);
  EXPECT_FALSE(Holds(envelope, "result = 42"));
  EXPECT_TRUE(
      Holds(Produced(envelope, Keys({kVendor})), "initial result = 42;"));
  EXPECT_TRUE(Holds(Produced(envelope, Keys({kUser})), "initial result = 42;"));
  EXPECT_TRUE(StaysSealedUnder(envelope, PreprocConfig{}, "result = 42"));
}

TEST(DigitalEnvelopes,
     TheKeyBlockCarriesTheSymmetricKeyItselfAsTheAnnexPrefers) {
  std::string envelope = TheEnvelope();
  EXPECT_FALSE(Holds(envelope, "data_decrypt_key"));
  std::string buffer = FirstKeyBlockBuffer(envelope, kVendor.key);
  EXPECT_TRUE(Holds(buffer, "`pragma protect data_method="));
  EXPECT_TRUE(Holds(buffer, "`pragma protect data_decrypt_key\n"));
  EXPECT_TRUE(FirstKeyBlockBuffer(envelope, kUser.key).empty());
}

std::string Stating(std::string_view keyword, std::string_view value) {
  std::string line = "`pragma protect ";
  line.append(keyword).append("=\"").append(value).append("\"\n");
  return line;
}

TEST(DigitalEnvelopes, AHeldDataKeyReachesARecipientWithoutIt) {
  std::string src = Stating("data_keyowner", kUser.owner);
  src += Stating("data_keyname", kUser.key_name);
  src += Stating("key_keyowner", kVendor.owner);
  src += Stating("key_keyname", kVendor.key_name);
  src += "`pragma protect begin\n";
  src.append(kDesign).append("`pragma protect end\n");
  std::string envelope = EncryptingRun(src, "", Keys({kVendor, kUser}));
  EXPECT_FALSE(Holds(envelope, "result = 42"));
  std::string sealed;
  EXPECT_TRUE(OpenProtectedBlock(ProtectBlockBeneath(envelope, "data_block"),
                                 kUser.key, &sealed));
  EXPECT_EQ(sealed, kDesign);
  EXPECT_TRUE(
      Holds(Produced(envelope, Keys({kVendor})), "initial result = 42;"));
}

std::string EnvelopeNamingItsDataKey() {
  std::string named = Stating("data_keyowner", kUser.owner);
  named += Stating("data_keyname", kUser.key_name);
  std::string envelope = "`pragma protect begin_protected\n";
  envelope += Stating("key_keyowner", kVendor.owner);
  envelope += Stating("key_keyname", kVendor.key_name);
  envelope.append(kKeyBlockAnnouncement);
  envelope.append(EncryptProtectedRegion(named, kVendor.key));
  envelope += "\n`pragma protect data_block\n";
  envelope.append(EncryptProtectedRegion(kDesign, kUser.key));
  envelope += "\n`pragma protect end_protected\n";
  return envelope;
}

TEST(DigitalEnvelopes, AKeyBlockNamingTheDataKeyNeedsThatKeyAtTheReader) {
  std::string envelope = EnvelopeNamingItsDataKey();
  EXPECT_TRUE(Holds(Produced(envelope, Keys({kVendor, kUser})),
                    "initial result = 42;"));
  PreprocConfig recipient_alone;
  recipient_alone.protect_keys = Keys({kVendor});
  EXPECT_TRUE(StaysSealedUnder(envelope, recipient_alone, "result = 42"));
}

}  // namespace
