#pragma once

#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "helpers_encrypting_run.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

inline constexpr std::string_view kProbeOwner = "probe-owner";
inline constexpr std::string_view kProbeKeyName = "probe-name";
inline constexpr std::string_view kProbeKey = "probe-key-7f31c";
inline constexpr std::string_view kProbeDesign =
    "module keyword_probe_m; endmodule";

inline std::string ProbeNames() {
  std::string names = "`pragma protect data_keyowner=\"";
  names.append(kProbeOwner).append("\", data_keyname=\"");
  names.append(kProbeKeyName).append("\"\n");
  return names;
}

inline std::string ProbeEnvelope() {
  std::string region = "`pragma protect begin\n";
  region.append(kProbeDesign).append("\n`pragma protect end\n");
  return EncryptingRun(region, kProbeKey);
}

inline PreprocConfig HoldingTheProbeKey(PreprocConfig config = {}) {
  config.protect_keys.Add({std::string(kProbeOwner), std::string(kProbeKeyName),
                           std::string(kProbeKey)});
  return config;
}

struct KeywordProbe {
  SourceManager mgr;
  DiagEngine diag{mgr};
  Preprocessor pp{mgr, diag, HoldingTheProbeKey()};
  std::string text;

  KeywordProbe() { diag.SetQuiet(true); }

  explicit KeywordProbe(const std::string& src) : KeywordProbe() { Read(src); }

  void Read(const std::string& src) {
    text += pp.Preprocess(mgr.AddFile("<test>", src));
  }

  bool ProbeOpens() {
    std::string opened = pp.Preprocess(mgr.AddFile("<probe>", ProbeEnvelope()));
    return opened.find(kProbeDesign) != std::string::npos;
  }
};
