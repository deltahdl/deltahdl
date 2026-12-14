#pragma once

#include <cstddef>
#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_envelope_probe.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"
#include "preprocessor/protect_processing.h"

using namespace delta;

inline constexpr std::string_view kReadingExchangeKey = "acme-exchange-key";

inline std::string EncryptedByTheAuthor(const std::string& src) {
  return EncryptEnvelopes(src, kReadingExchangeKey);
}

struct EncryptionRun {
  SourceManager mgr;
  ReadTrackedDiagEngine diag{mgr};
  Diagnosed diagnosed{diag};
  std::string text;

  explicit EncryptionRun(const std::string& src)
      : text(EncryptEnvelopes(src, kReadingExchangeKey, ProtectKeyList(), &diag,
                              mgr.AddFile("<test>", src))) {}
};

struct KeylessEncryptionRun {
  SourceManager mgr;
  ReadTrackedDiagEngine diag{mgr};
  Diagnosed diagnosed{diag};
  std::string text;

  explicit KeylessEncryptionRun(const std::string& src)
      : text(EncryptEnvelopes(src, {}, ProtectKeyList(), &diag,
                              mgr.AddFile("<test>", src))) {}
};

struct ReadSource {
  static PreprocConfig KeyConfig(std::string_view key) {
    PreprocConfig config;
    config.protect_key = std::string(key);
    return config;
  }

  static PreprocConfig KeysConfig(const ProtectKeyList& keys) {
    PreprocConfig config;
    config.protect_keys = keys;
    return config;
  }

  SourceManager mgr;
  ReadTrackedDiagEngine diag{mgr};
  Diagnosed diagnosed{diag};
  PreprocConfig config;
  Preprocessor pp;
  std::string source;
  std::string text;

  explicit ReadSource(const std::string& src, std::string_view key = {})
      : config(KeyConfig(key)), pp(mgr, diag, config), source(src) {
    text = pp.Preprocess(mgr.AddFile("<test>", src));
  }

  ReadSource(const std::string& src, const PreprocConfig& read_config)
      : config(read_config), pp(mgr, diag, config), source(src) {
    text = pp.Preprocess(mgr.AddFile("<test>", src));
  }

  size_t OpenEncryptionEnvelopes() const {
    return OpenEnvelopesAfter(source, config).encryption;
  }

  size_t OpenDecryptionEnvelopes() const {
    return OpenEnvelopesAfter(source, config).decryption;
  }

  bool Protected() const { return OpenDecryptionEnvelopes() > 0; }
};
