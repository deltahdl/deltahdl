#pragma once

#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "helpers_protect_block_lines.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_encoding.h"
#include "preprocessor/protect_processing.h"

inline constexpr std::string_view kDigestBlockOpening =
    "`pragma protect digest_block\n";

struct ReadUnderTheKey {
  delta::SourceManager mgr;
  delta::DiagEngine diag{mgr};
  delta::Preprocessor pp;
  std::string text;

  ReadUnderTheKey(const std::string& src, std::string_view key)
      : pp(mgr, diag, KeyConfig(key)) {
    text = pp.Preprocess(mgr.AddFile("<test>", src));
  }

  static delta::PreprocConfig KeyConfig(std::string_view key) {
    delta::PreprocConfig config;
    config.protect_key = std::string(key);
    return config;
  }

  bool Holds(std::string_view needle) const {
    return text.find(needle) != std::string::npos;
  }
};

inline constexpr std::string_view kAlteredDigestReport =
    "protect pragma digest block disagrees with the block it follows";

inline std::string WithItsLastDigestAltered(
    std::string envelope, std::string_view key, std::string_view cipher = {},
    std::string_view enctype = delta::kBlockEnctype) {
  size_t opened = envelope.rfind(kDigestBlockOpening);
  ProtectBlockLine line;
  if (opened != std::string::npos) {
    line = ProtectBlockLineAfter(std::string_view(envelope).substr(opened),
                                 kDigestBlockOpening);
    line.from += opened;
  }
  std::string bytes;
  std::string digest;
  if (opened == std::string::npos ||
      !delta::DecodeProtectBlock(
          std::string_view(envelope).substr(line.from, line.size), enctype,
          &bytes) ||
      !delta::DecryptProtectedBlock(bytes, key, &digest, cipher) ||
      digest.empty()) {
    ADD_FAILURE() << "no digest block opens under " << key << " in "
                  << envelope;
    return envelope;
  }
  digest[0] = static_cast<char>(static_cast<unsigned char>(digest[0]) ^ 1U);
  envelope.replace(line.from, line.size,
                   delta::EncryptProtectedRegion(digest, key, enctype, cipher));
  return envelope;
}

inline ::testing::AssertionResult ReportsTheDigestAlteredAt(
    const delta::DiagEngine& diag, uint32_t block_line) {
  return ReportedError(diag.Diagnostics(), kAlteredDigestReport, block_line,
                       "34.5.22");
}

inline ::testing::AssertionResult ReportsTheLastDigestAltered(
    const delta::DiagEngine& diag, std::string_view src) {
  size_t opened = src.rfind(kDigestBlockOpening);
  if (opened == std::string_view::npos) {
    return ::testing::AssertionFailure() << "no digest block in " << src;
  }
  auto block_line = static_cast<uint32_t>(
      std::count(src.begin(), src.begin() + static_cast<std::ptrdiff_t>(opened),
                 '\n') +
      2);
  return ReportsTheDigestAlteredAt(diag, block_line);
}

inline bool ReportsAnAlteredDigest(const delta::DiagEngine& diag) {
  return std::any_of(diag.Diagnostics().begin(), diag.Diagnostics().end(),
                     [](const delta::Diagnostic& reported) {
                       return reported.message.find(kAlteredDigestReport) !=
                              std::string::npos;
                     });
}
