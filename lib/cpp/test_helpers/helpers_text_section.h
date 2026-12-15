#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

inline std::string TextFrom(const std::string& text, std::string_view marker) {
  const size_t kAt = text.find(marker);
  if (kAt == std::string::npos) {
    ADD_FAILURE() << "no '" << marker << "' in:\n" << text;
    return "";
  }
  return text.substr(kAt);
}

inline std::string TextBetween(const std::string& text, std::string_view begin,
                               std::string_view end) {
  const size_t kBegin = text.find(begin);
  if (kBegin == std::string::npos) {
    ADD_FAILURE() << "no '" << begin << "' in:\n" << text;
    return "";
  }
  const size_t kFrom = kBegin + begin.size();
  const size_t kTo = text.find(end, kFrom);
  if (kTo == std::string::npos) {
    ADD_FAILURE() << "no '" << end << "' after '" << begin << "' in:\n" << text;
    return "";
  }
  return text.substr(kFrom, kTo - kFrom);
}
