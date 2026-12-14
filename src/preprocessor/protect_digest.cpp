#include "preprocessor/protect_digest.h"

#include <string>
#include <string_view>

#include "preprocessor/protect_digest_algorithms.h"
#include "preprocessor/protect_keywords.h"

namespace delta {
namespace {

constexpr ProtectDigestAlgorithm kProtectDigestAlgorithms[] = {
    {kSha1DigestMethod, true},
    {kMd5DigestMethod, true},
    {kMd2DigestMethod, false},
    {kRipemd160DigestMethod, false},
};

const ProtectDigestAlgorithm* RowOfDigestTable(std::string_view identifier) {
  for (const ProtectDigestAlgorithm& row : kProtectDigestAlgorithms) {
    if (row.identifier == identifier) return &row;
  }
  return nullptr;
}

}  // namespace

bool IsRequiredProtectDigestAlgorithm(std::string_view identifier) {
  const ProtectDigestAlgorithm* row = RowOfDigestTable(identifier);
  return row != nullptr && row->required;
}

bool ProtectDigestIsAvailable(std::string_view identifier) {
  return IsRequiredProtectDigestAlgorithm(identifier);
}

ProtectKeywordValue ProtectDigestMethodInEffect(
    const ProtectKeywordScope& scope) {
  ProtectKeywordValue written = scope.ValueOf(kDigestMethodKeyword);
  if (!written.defaulted && !written.value.empty()) return written;
  return {std::string(kDefaultDigestMethod), true};
}

bool ProtectMessageDigest(std::string_view data, std::string_view identifier,
                          std::string* digest) {
  if (identifier == kSha1DigestMethod) {
    digest->assign(Sha1Digest(data));
    return true;
  }
  if (identifier == kMd5DigestMethod) {
    digest->assign(Md5Digest(data));
    return true;
  }
  return false;
}

}  // namespace delta
