#pragma once

#include <string>
#include <string_view>

namespace delta {

class SimContext;

void OpenCommandLineVcd(SimContext& ctx, std::string_view top,
                        const std::string& file);

}  // namespace delta
