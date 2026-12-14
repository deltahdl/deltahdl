#include "preprocessor/protect_envelope.h"

#include <string_view>

namespace delta {

bool OpensEncryptionEnvelope(std::string_view keyword, bool has_value) {
  return keyword == kBeginEncryptionKeyword && !has_value;
}

bool ClosesEncryptionEnvelope(std::string_view keyword, bool has_value) {
  return keyword == kEndEncryptionKeyword && !has_value;
}

bool OpensDecryptionEnvelope(std::string_view keyword, bool has_value) {
  return keyword == kBeginDecryptionKeyword && !has_value;
}

bool ClosesDecryptionEnvelope(std::string_view keyword, bool has_value) {
  return keyword == kEndDecryptionKeyword && !has_value;
}

bool ProtectEnvelopeState::Apply(std::string_view keyword) {
  if (keyword == kBeginEncryptionKeyword) {
    ++encryption_depth_;
    return true;
  }
  if (keyword == kBeginDecryptionKeyword) {
    if (decryption_depth_ >= kNestedDecryptionEnvelopeLimit) return false;
    ++decryption_depth_;
    return true;
  }
  if (keyword == kEndEncryptionKeyword && encryption_depth_ > 0) {
    --encryption_depth_;
  }
  if (keyword == kEndDecryptionKeyword && decryption_depth_ > 0) {
    --decryption_depth_;
  }
  return true;
}

}  // namespace delta
