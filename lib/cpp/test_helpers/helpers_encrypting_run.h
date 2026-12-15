#pragma once

#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_encoding.h"
#include "preprocessor/protect_keywords.h"
#include "preprocessor/protect_processing.h"

using namespace delta;

inline std::string EncryptingRun(std::string_view source_text,
                                 std::string_view exchange_key,
                                 const ProtectKeyList& keys = ProtectKeyList(),
                                 DiagEngine* diag = nullptr,
                                 uint32_t file_id = 0) {
  SourceManager own_mgr;
  GuardedDiagEngine own_diag(own_mgr);
  if (diag == nullptr) {
    own_diag.Engine().SetQuiet(true);
    diag = &own_diag.Engine();
    file_id = own_mgr.AddFile("<test>", std::string(source_text));
  }
  EnvelopeEncryptor encryptor(exchange_key, keys, *diag);
  std::string written = encryptor.Encrypt(source_text, file_id);
  written.append(encryptor.Finish());
  return written;
}

struct DrawnReport {
  std::string_view message;
  uint32_t line = 0;
  std::string_view subclause;
};

inline DrawnReport RegionLeftUnencrypted(uint32_t line) {
  return {
      "protect pragma encryption envelope has no key to be encrypted "
      "under, so it is written out unencrypted",
      line, "34.3.1"};
}

inline DrawnReport DataKeynameReachesNoKey(uint32_t line) {
  return {
      "protect pragma data_keyname names no key held by the data_keyowner "
      "in effect",
      line, "34.5.12"};
}

inline DrawnReport KeyKeynameReachesNoKey(uint32_t line) {
  return {
      "protect pragma key_keyname names no key held by the key_keyowner in "
      "effect",
      line, "34.5.25"};
}

inline DrawnReport CaesarIsNotProvided(uint32_t line) {
  return {
      "protect pragma data_method asks for an encryption algorithm this "
      "implementation does not provide: x-caesar",
      line, "34.5.11.2"};
}

inline DrawnReport DataBlockOutsideASealedModel(uint32_t line) {
  return {
      "protect pragma data_block is written where no previously generated "
      "begin_protected-end_protected block contains it",
      line, "34.5.15"};
}

inline DrawnReport MalformedPragmaExpression(uint32_t line) {
  return {"malformed pragma_expression after pragma_name", line, "22.11"};
}

inline std::string EncryptingRunThatReports(
    const std::string& source, std::string_view exchange_key,
    const ProtectKeyList& keys, const std::vector<DrawnReport>& reports) {
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  diag.Engine().SetQuiet(true);
  std::string written =
      EncryptingRun(source, exchange_key, keys, &diag.Engine(),
                    mgr.AddFile("<test>", source));
  for (const DrawnReport& report : reports) {
    EXPECT_TRUE(ReportedError(diag.Diagnostics(), report.message, report.line,
                              report.subclause));
  }
  EXPECT_EQ(diag.ErrorCount(), reports.size()) << source;
  return written;
}

inline ::testing::AssertionResult ReportsTheDataBlockSealed(
    const DiagnosticView& diags, std::string_view envelope) {
  return ReportedError(
      diags,
      "protect pragma data block cannot be decrypted with the key supplied",
      LineHolding(envelope, "`pragma protect data_block") + 1, "34.3.2");
}

inline bool StaysSealedUnder(const std::string& envelope, PreprocConfig config,
                             std::string_view cleartext) {
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  Preprocessor pp(mgr, diag, std::move(config));
  const std::string kText = pp.Preprocess(mgr.AddFile("<envelope>", envelope));
  EXPECT_TRUE(ReportsTheDataBlockSealed(diag.Diagnostics(), envelope));
  return kText.find(cleartext) == std::string::npos;
}

inline bool OpenProtectedBlock(std::string_view text, std::string_view key,
                               std::string* cleartext,
                               std::string_view enctype = kBlockEnctype,
                               std::string_view method = {}) {
  ProtectEncoding encoding;
  encoding.enctype = std::string(enctype);
  std::string block;
  if (ReadProtectEncodedValue(text, encoding, &block) !=
      ProtectEncodedValueRead::kRead) {
    return false;
  }
  return DecryptProtectedBlock(block, key, cleartext, method);
}
