#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/rtlir.h"
#include "simulator/lowerer_register.h"
#include "simulator/net.h"
#include "simulator/nettype_resolution.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {

namespace {

struct NetArraySite {
  const RtlirNet& net;
  const TimeScale& scale;
  SimContext& ctx;
  Arena& arena;
};

std::vector<Net*> CreateNetArrayLeaves(const std::string& prefix,
                                       std::size_t depth,
                                       const NetArraySite& site) {
  const std::vector<RtlirUnpackedDim>& dims = site.net.unpacked_dims;
  const RtlirUnpackedDim& dim = dims[depth];
  const bool kLast = depth + 1 == dims.size();
  std::vector<Net*> leaves;
  for (int64_t index = dim.Low(); index < dim.Low() + dim.Size(); ++index) {
    auto* key = site.arena.Create<std::string>(prefix + "[" +
                                               std::to_string(index) + "]");
    if (kLast) {
      leaves.push_back(
          CreateNetStorage(*key, site.net, site.scale, site.ctx, site.arena));
    } else {
      std::vector<Net*> inner = CreateNetArrayLeaves(*key, depth + 1, site);
      leaves.insert(leaves.end(), inner.begin(), inner.end());
    }
  }
  if (depth + site.net.nettype_value_dims == dims.size()) {
    ResolveNettypeArrayAsAWhole(
        leaves, std::span<const RtlirUnpackedDim>(dims).subspan(depth),
        site.net, site.ctx);
  }
  return leaves;
}

}  // namespace

void CreateNetArrayElements(std::string_view name, const RtlirNet& net,
                            const TimeScale& scale, SimContext& ctx,
                            Arena& arena) {
  if (net.unpacked_dims.empty()) return;
  if (std::ranges::any_of(net.unpacked_dims, [](const RtlirUnpackedDim& dim) {
        return dim.Low() < 0;
      })) {
    return;
  }
  const RtlirUnpackedDim& outer = net.unpacked_dims.front();
  ArrayInfo info;
  info.lo = static_cast<uint32_t>(outer.Low());
  info.size = outer.Size();
  info.elem_width = net.width;
  info.is_descending = outer.left > outer.right;
  if (net.unpacked_dims.size() > 1) {
    for (const RtlirUnpackedDim& dim : net.unpacked_dims) {
      info.dim_los.push_back(static_cast<uint32_t>(dim.Low()));
      info.dim_sizes.push_back(dim.Size());
      info.dim_descending.push_back(dim.left > dim.right);
    }
  }
  ctx.RegisterArray(name, info);
  CreateNetArrayLeaves(std::string(name), 0, {net, scale, ctx, arena});
}

}  // namespace delta
