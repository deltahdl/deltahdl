#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

inline std::string InQuotes(std::string_view value) {
  std::string text = "\"";
  text.append(value).append("\"");
  return text;
}

inline std::string ThroughEndProtected(const std::string& envelope) {
  constexpr std::string_view kEnds = "`pragma protect end_protected\n";
  std::size_t at = envelope.rfind(kEnds);
  EXPECT_NE(at, std::string::npos) << envelope;
  if (at == std::string::npos) return envelope;
  return envelope.substr(0, at + kEnds.size());
}
