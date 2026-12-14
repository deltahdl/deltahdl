#pragma once

#include <cstddef>
#include <string_view>

namespace delta {

inline constexpr std::string_view kProtectPragmaName = "protect";

inline constexpr std::string_view kBeginEncryptionKeyword = "begin";

inline constexpr std::string_view kEndEncryptionKeyword = "end";

bool OpensEncryptionEnvelope(std::string_view keyword, bool has_value);

bool ClosesEncryptionEnvelope(std::string_view keyword, bool has_value);

inline constexpr std::string_view kBeginDecryptionKeyword = "begin_protected";

bool OpensDecryptionEnvelope(std::string_view keyword, bool has_value);

inline constexpr std::string_view kEndDecryptionKeyword = "end_protected";

bool ClosesDecryptionEnvelope(std::string_view keyword, bool has_value);

class ProtectEnvelopeState {
 public:
  static constexpr size_t kMinNestedDecryptionEnvelopes = 8;
  static constexpr size_t kNestedDecryptionEnvelopeLimit = 64;
  static_assert(kNestedDecryptionEnvelopeLimit >=
                kMinNestedDecryptionEnvelopes);

  bool Apply(std::string_view keyword);

  size_t EncryptionEnvelopeDepth() const { return encryption_depth_; }
  size_t DecryptionEnvelopeDepth() const { return decryption_depth_; }
  bool InProtectedRegion() const { return decryption_depth_ > 0; }

 private:
  size_t encryption_depth_ = 0;
  size_t decryption_depth_ = 0;
};

}  // namespace delta
