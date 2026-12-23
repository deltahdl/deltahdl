#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "common/types.h"

namespace delta {

std::string FormatDecimalDigits(const Logic4Vec& val);

uint32_t AutoDecimalFieldWidth(const Logic4Vec& val);

std::string PaddedLeft(const std::string& text, size_t width, char pad);

std::string FormatReal(const Logic4Vec& val, std::string_view specification);

std::string FormatRealAsInt(const Logic4Vec& val);

}  // namespace delta
