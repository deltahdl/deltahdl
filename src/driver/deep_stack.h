#pragma once

#include <cstddef>
#include <functional>

namespace delta {

int RunOnStackOf(std::size_t stack_bytes, const std::function<int()>& run);

}  // namespace delta
