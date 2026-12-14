#pragma once

#include <string_view>

#include "preprocessor/protect_keywords.h"

namespace delta {

inline constexpr std::string_view kKeyMethodKeyword = "key_method";

inline constexpr std::string_view kDesCbcMethod = "des-cbc";

ProtectKeywordValue ProtectKeyMethodInEffect(const ProtectKeywordScope& scope);

}  // namespace delta
