#pragma once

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
                                 const RtlirUnpackedDim& dim,
                                 const RtlirNet& net, SimContext& ctx);

bool ResolveThroughNettypeFunction(Net& net, Arena& arena);

}  // namespace delta
