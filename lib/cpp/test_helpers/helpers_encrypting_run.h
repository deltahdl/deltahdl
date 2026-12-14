#pragma once

#include <cstdint>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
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
  DiagEngine own_diag(own_mgr);
  if (diag == nullptr) {
    own_diag.SetQuiet(true);
    diag = &own_diag;
    file_id = own_mgr.AddFile("<test>", std::string(source_text));
  }
  EnvelopeEncryptor encryptor(exchange_key, keys, *diag);
  std::string written = encryptor.Encrypt(source_text, file_id);
  written.append(encryptor.Finish());
  return written;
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
