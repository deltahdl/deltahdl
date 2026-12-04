#pragma once

#include <span>
#include <string_view>
#include <vector>

namespace delta {

class Arena;
class SimContext;
struct Net;
struct RtlirNet;
struct RtlirUnpackedDim;

void AttachNettypeResolution(Net& net, std::string_view func_name,
                             SimContext& ctx);

void ResolveNettypeArrayAsAWhole(std::vector<Net*> leaves,
                                 std::span<const RtlirUnpackedDim> dims,
                                 const RtlirNet& net, SimContext& ctx);

bool ResolveThroughNettypeFunction(Net& net, Arena& arena);

}  // namespace delta
