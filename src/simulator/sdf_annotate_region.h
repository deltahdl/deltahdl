#pragma once

#include <optional>
#include <string>

namespace delta {

class Arena;
class SimContext;
struct Expr;
struct SdfFile;

std::optional<std::string> SdfAnnotateRegion(const Expr& call, SimContext& ctx,
                                             Arena& arena);

void PlaceSdfCells(SdfFile& file, const std::string& region,
                   const SimContext& ctx);

}  // namespace delta
