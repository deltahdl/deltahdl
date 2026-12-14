#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "helpers_encrypting_run.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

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

inline std::string ProbeEnvelope() {
  std::string region = "`pragma protect begin\n";
  region.append(kProbeDesign).append("\n`pragma protect end\n");
  return EncryptingRun(region, kProbeKey);
}

inline std::string ProbeEnvelopeLeavingOut(std::string_view directive) {
  std::string envelope = ProbeEnvelope();
  size_t at = envelope.find(directive);
  if (at == std::string::npos) {
    ADD_FAILURE() << "the probe envelope writes no " << directive;
    return envelope;
  }
  size_t ends = envelope.find('\n', at);
  envelope.erase(at, ends == std::string::npos ? ends : ends + 1 - at);
  return envelope;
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
  DiagEngine diag{mgr};
  Preprocessor pp;
  std::string text;

  explicit KeywordProbe(const PreprocConfig& config = HoldingTheProbeKey())
      : pp(mgr, diag, config) {
    diag.SetQuiet(true);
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
