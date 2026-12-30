#pragma once

#include <string_view>

namespace delta {

inline constexpr std::string_view kTypeNameMarks = "\x1e\x1f";
inline constexpr char kOwnNameMark = kTypeNameMarks[0];
inline constexpr char kSecondNameMark = kTypeNameMarks[1];

}  // namespace delta
