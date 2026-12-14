#pragma once

#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_digest_block.h"
#include "preprocessor/protect_keywords.h"

struct ReadUnderKeys {
  delta::SourceManager mgr;
  delta::DiagEngine diag{mgr};
  delta::Preprocessor pp;
  std::string text;

  ReadUnderKeys(const std::string& src, const delta::ProtectKeyList& keys)
      : pp(mgr, diag, KeysConfig(keys)) {
    text = pp.Preprocess(mgr.AddFile("<test>", src));
  }

  static delta::PreprocConfig KeysConfig(const delta::ProtectKeyList& keys) {
    delta::PreprocConfig config;
    config.protect_keys = keys;
    return config;
  }

  delta::ProtectDigestCheck DigestCheck() const {
    return pp.LastDigestBlockCheck();
  }

  bool Holds(std::string_view needle) const {
    return text.find(needle) != std::string::npos;
  }
};
