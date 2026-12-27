#pragma once

#include <string_view>

namespace delta {

bool IsStandardSystemFunction(std::string_view name);

bool TakesADataType(std::string_view name);

}  // namespace delta
