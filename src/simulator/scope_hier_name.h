#pragma once

#include <string>
#include <string_view>

namespace delta {

class SimContext;
struct Process;

std::string ScopeHierName(const SimContext& ctx);

std::string LibraryBinding(const SimContext& ctx);

std::string InstanceHierName(std::string_view inst_prefix,
                             const SimContext& ctx);

std::string ProcessHierName(const Process& proc, const SimContext& ctx);

}  // namespace delta
