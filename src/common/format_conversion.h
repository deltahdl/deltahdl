#pragma once

#include <cstddef>
#include <functional>
#include <string>
#include <string_view>
#include <vector>

namespace delta {

struct FormatConversion {
  std::string_view text;
  size_t offset = 0;
  char letter = '\0';
  bool has_width = false;
  size_t width = 0;
  bool only_real = false;

  bool IsReal() const;
  bool IsDefined() const;
  bool TakesArgument() const;
};

std::vector<FormatConversion> FormatConversions(std::string_view fmt);

size_t CountFormatConversions(std::string_view fmt);

using ConversionText = std::function<std::string(const FormatConversion&)>;

std::string RenderFormat(std::string_view fmt, const ConversionText& text_of);

}  // namespace delta
