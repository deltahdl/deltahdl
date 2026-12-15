#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_diagnostic_view.h"
#include "helpers_encrypting_run.h"
#include "helpers_protect_block_lines.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_encoding.h"
#include "preprocessor/protect_keywords.h"
#include "preprocessor/protect_processing.h"

using namespace delta;

inline constexpr std::string_view kProbeOwner = "probe-owner";
inline constexpr std::string_view kProbeKeyName = "probe_name";
inline constexpr std::string_view kProbeNumberName = "1997";
inline constexpr std::string_view kProbeEscapedName = "\\probe-esc";
inline constexpr std::string_view kDecoyKeyName = "decoy_name";
inline constexpr std::string_view kProbeKey = "probe-key-7f31c";
inline constexpr std::string_view kDecoyKey = "decoy-key-55e1d";
inline constexpr std::string_view kProbeDesign =
    "module keyword_probe_m; endmodule";

inline std::string ProbeNamesWriting(std::string_view written_name) {
  std::string names = "`pragma protect data_keyowner=\"";
  names.append(kProbeOwner).append("\", data_keyname=");
  names.append(written_name).append("\n");
  return names;
}

inline std::string ProbeNames() {
  std::string quoted = "\"";
  quoted.append(kProbeKeyName).append("\"");
  return ProbeNamesWriting(quoted);
}

inline std::string ProbeEnvelope(std::string_view inside = "") {
  std::string region = "`pragma protect begin\n";
  region.append(inside);
  region.append(kProbeDesign).append("\n`pragma protect end\n");
  return EncryptingRun(region, kProbeKey);
}

inline std::string LeavingOutEvery(std::string text,
                                   std::string_view directive) {
  size_t at = text.find(directive);
  if (at == std::string::npos) {
    ADD_FAILURE() << "no " << directive << " is written in " << text;
    return text;
  }
  while (at != std::string::npos) {
    size_t ends = text.find('\n', at);
    text.erase(at, ends == std::string::npos ? ends : ends + 1 - at);
    at = text.find(directive, at);
  }
  return text;
}

inline std::string ProbeEnvelopeLeavingOut(std::string_view directive) {
  return LeavingOutEvery(ProbeEnvelope(), directive);
}

inline std::string KeyBlockProbeEnvelope(std::string_view described = "") {
  ProtectKeyList keys;
  keys.Add({std::string(kProbeOwner), std::string(kProbeKeyName),
            std::string(kProbeKey)});
  std::string region = "`pragma protect begin\n";
  region.append("`pragma protect key_keyowner=\"")
      .append(kProbeOwner)
      .append("\"\n");
  region.append("`pragma protect key_keyname=\"")
      .append(kProbeKeyName)
      .append("\"\n");
  region.append(described);
  region.append(kProbeDesign).append("\n`pragma protect end\n");
  return LeavingOutEvery(LeavingOutEvery(EncryptingRun(region, "", keys),
                                         "`pragma protect key_keyowner="),
                         "`pragma protect key_keyname=");
}

inline std::string ProbeKeyNames() {
  std::string names = "`pragma protect key_keyowner=\"";
  names.append(kProbeOwner).append("\", key_keyname=\"");
  names.append(kProbeKeyName).append("\"\n");
  return names;
}

inline std::string KeyBlockUnderDesCbc() {
  return LeavingOutEvery(
      KeyBlockProbeEnvelope("`pragma protect key_method=\"des-cbc\"\n"),
      "`pragma protect key_method=");
}

inline constexpr std::string_view kDigestBlockRequest =
    "`pragma protect digest_block\n";

inline std::string DigestedProbeEnvelope(std::string_view described) {
  std::string region(described);
  region.append("`pragma protect begin\n").append(kDigestBlockRequest);
  region.append(kProbeDesign).append("\n`pragma protect end\n");
  return EncryptingRun(region, kProbeKey);
}

inline std::string DigestedStatingNoMethod(std::string_view method) {
  std::string described = "`pragma protect digest_method=\"";
  described.append(method).append("\"\n");
  return LeavingOutEvery(DigestedProbeEnvelope(described),
                         "`pragma protect digest_method=");
}

inline std::string AlteredDigestEnvelope(std::string_view described,
                                         std::string_view sealed_under) {
  std::string envelope = DigestedProbeEnvelope(described);
  ProtectBlockLine line = ProtectBlockLineAfter(envelope, kDigestBlockRequest);
  std::string bytes;
  std::string digest;
  if (line.from == std::string::npos ||
      !DecodeProtectBlock(
          std::string_view(envelope).substr(line.from, line.size),
          kBlockEnctype, &bytes) ||
      !DecryptProtectedBlock(bytes, kProbeKey, &digest, sealed_under) ||
      digest.empty()) {
    ADD_FAILURE() << "no digest block opens under " << sealed_under << " in "
                  << envelope;
    return envelope;
  }
  digest[0] = static_cast<char>(static_cast<unsigned char>(digest[0]) ^ 1U);
  envelope.replace(
      line.from, line.size,
      EncryptProtectedRegion(digest, kProbeKey, kBlockEnctype, sealed_under));
  return envelope;
}

inline ::testing::AssertionResult ReportsTheDigestAltered(
    const DiagnosticView& diags, std::string_view envelope) {
  return ReportedError(
      diags, "protect pragma digest block disagrees with the block it follows",
      LineHolding(envelope, "`pragma protect digest_block") + 1, "34.5.22");
}

inline PreprocConfig HoldingTheProbeKeyAlone() {
  PreprocConfig config;
  config.protect_key = std::string(kProbeKey);
  return config;
}

inline PreprocConfig HoldingTheProbeKey(PreprocConfig config = {}) {
  for (std::string_view name :
       {kProbeKeyName, kProbeNumberName, kProbeEscapedName}) {
    config.protect_keys.Add(
        {std::string(kProbeOwner), std::string(name), std::string(kProbeKey)});
  }
  config.protect_keys.Add({std::string(kProbeOwner), std::string(kDecoyKeyName),
                           std::string(kDecoyKey)});
  return config;
}

inline PreprocConfig HoldingTheProbeKeyAs(std::string_view owner,
                                          std::string_view name) {
  PreprocConfig config;
  config.protect_keys.Add(
      {std::string(owner), std::string(name), std::string(kProbeKey)});
  return config;
}

struct KeywordProbe {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Preprocessor pp;
  std::string text;

  explicit KeywordProbe(const PreprocConfig& config = HoldingTheProbeKey())
      : pp(mgr, diag, config) {
    diag.Engine().SetQuiet(true);
  }

  explicit KeywordProbe(const std::string& src) : KeywordProbe() { Read(src); }

  void Read(const std::string& src, const std::string& path = "<test>") {
    text += pp.Preprocess(mgr.AddFile(path, src));
  }

  bool Opens(const std::string& envelope) {
    std::string opened = pp.Preprocess(mgr.AddFile("<probe>", envelope));
    return opened.find(kProbeDesign) != std::string::npos;
  }

  bool ProbeOpens() { return Opens(ProbeEnvelope()); }

  bool KeyBlockProbeOpens() { return Opens(KeyBlockProbeEnvelope()); }

  ::testing::AssertionResult StaysSealed(const std::string& envelope) {
    if (Opens(envelope)) {
      return ::testing::AssertionFailure() << "opened:\n" << envelope;
    }
    return ReportsTheDataBlockSealed(diag.Diagnostics(), envelope);
  }

  ::testing::AssertionResult ProbeStaysSealed() {
    return StaysSealed(ProbeEnvelope());
  }

  ::testing::AssertionResult KeyBlockProbeStaysSealed() {
    return StaysSealed(KeyBlockProbeEnvelope());
  }
};

inline std::string ProbeWithoutItsMethod() {
  return ProbeEnvelopeLeavingOut("`pragma protect data_method=");
}

inline void ExpectTheBlockReadUnderMethod(const std::string& src,
                                          std::string_view method) {
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  probe.Read(src);
  EXPECT_FALSE(probe.diag.HasErrors()) << src;
  std::string envelope = ProbeWithoutItsMethod();
  EXPECT_FALSE(probe.Opens(envelope)) << src;
  std::string message =
      "protect pragma data block states an encryption algorithm this "
      "implementation does not provide: ";
  message.append(method);
  EXPECT_TRUE(ReportedError(
      probe.diag.Diagnostics(), message,
      LineHolding(envelope, "`pragma protect data_block") + 1, "34.5.11.2"))
      << src;
}

inline bool KeyBlockOpensAfter(const std::string& src,
                               const PreprocConfig& config) {
  KeywordProbe probe(config);
  probe.Read(src);
  return probe.KeyBlockProbeOpens();
}

inline ::testing::AssertionResult KeyBlockStaysSealedAfter(
    const std::string& src, const PreprocConfig& config) {
  KeywordProbe probe(config);
  probe.Read(src);
  return probe.KeyBlockProbeStaysSealed();
}
