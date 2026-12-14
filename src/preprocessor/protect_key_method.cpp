#include "preprocessor/protect_key_method.h"

#include <string>
#include <string_view>

#include "preprocessor/protect_keywords.h"

namespace delta {

ProtectKeywordValue ProtectKeyMethodInEffect(const ProtectKeywordScope& scope) {
  ProtectKeywordValue written = scope.ValueOf(kKeyMethodKeyword);
  if (!written.defaulted && !written.value.empty()) return written;
  return {std::string(), true};
}

}  // namespace delta
