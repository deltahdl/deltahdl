#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "common/packed_range.h"
#include "common/types.h"
#include "elaborator/rtlir.h"
#include "parser/ast_type.h"
#include "simulator/instance_prefix_override.h"
#include "simulator/sim_context.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_design_attach_build.h"
#include "simulator/vpi_design_attach_vars.h"
#include "simulator/vpi_design_walk.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {

std::vector<RtlirNet> VpiDeclaredNets(const RtlirModule& mod) {
  std::vector<RtlirNet> nets = mod.nets;
  for (const RtlirPort& port : mod.ports) {
    if (port.is_explicit_named || port.net_type == NetType::kNone ||
        port.is_interconnect)
      continue;
    const bool kDeclared = std::ranges::any_of(
        mod.nets, [&](const RtlirNet& net) { return net.name == port.name; });
    if (kDeclared) continue;
    RtlirNet& net = nets.emplace_back();
    net.name = port.name;
    net.width = port.width;
    net.dtype = port.dtype;
    net.data_kind = port.data_kind;
    net.has_declared_packed_dim = port.dtype != nullptr &&
                                  port.dtype->packed_dim_left != nullptr &&
                                  port.dtype->kind != DataTypeKind::kEnum;
    net.num_unpacked_dims = port.num_unpacked_dims;
    net.unpacked_dims = port.unpacked_dims;
    net.written_type = port.declared_type;
  }
  return nets;
}

bool VpiNetIsInterconnect(const RtlirNet& net) {
  return net.net_type == NetType::kInterconnect ||
         (net.written_type != nullptr && net.written_type->is_interconnect);
}

std::vector<RtlirVariable> VpiDeclaredVariables(const RtlirModule& mod) {
  std::vector<RtlirVariable> vars = mod.variables;
  for (const RtlirPort& port : mod.ports) {
    if (port.is_explicit_named || port.net_type != NetType::kNone ||
        port.is_interface_port)
      continue;
    const bool kDeclared = std::ranges::any_of(
        mod.variables,
        [&](const RtlirVariable& var) { return var.name == port.name; });
    if (kDeclared) continue;
    RtlirVariable& var = vars.emplace_back();
    var.name = port.name;
    var.width = port.width;
    var.dtype = port.dtype;
    var.decl_kind = port.data_kind;
    var.is_real = port.data_kind == DataTypeKind::kReal ||
                  port.data_kind == DataTypeKind::kRealtime;
    var.is_string = port.data_kind == DataTypeKind::kString;
    var.num_unpacked_dims = port.num_unpacked_dims;
    var.unpacked_dims = port.unpacked_dims;
    var.written_type = port.declared_type;
  }
  return vars;
}

std::vector<std::string> VpiDeclaredNetKeys(const RtlirNet& net,
                                            const std::string& prefix) {
  std::vector<std::string> keys{VpiFlatName(prefix, net.name)};
  for (const RtlirUnpackedDim& dim : net.unpacked_dims) {
    std::vector<std::string> elements;
    elements.reserve(keys.size() * static_cast<std::size_t>(dim.Size()));
    for (const std::string& outer : keys) {
      for (int64_t i = dim.Low(); i < dim.Low() + dim.Size(); ++i) {
        std::string element = outer;
        element += '[';
        element += std::to_string(i);
        element += ']';
        elements.push_back(std::move(element));
      }
    }
    keys = std::move(elements);
  }
  return keys;
}

namespace {

bool HasVarBits(const VpiObject& obj) {
  if (obj.type == kVpiReg || obj.type == vpiBitVar ||
      obj.type == vpiPackedArrayVar) {
    return true;
  }
  return (obj.type == vpiStructVar || obj.type == vpiUnionVar) &&
         obj.decl_vector;
}

std::optional<PackedDims> VarBitDims(const VpiObject& obj,
                                     const RtlirVariable& var,
                                     SimContext& ctx) {
  auto dims = DeclaredPackedDims(var.dtype, var.width, ctx);
  if (dims || obj.type == kVpiReg || obj.type == vpiBitVar || var.width == 0) {
    return dims;
  }
  return PackedDims{PackedRange::Implicit(var.width)};
}

struct BitTarget {
  VpiObject* parent;
  int bit_type;
  PackedDims dims;
};

void AddNetBitTargets(const RtlirModule* mod, const std::string& prefix,
                      const VpiObjectMap& objects, SimContext& ctx,
                      std::vector<BitTarget>& targets) {
  for (const RtlirNet& net : VpiDeclaredNets(*mod)) {
    if (VpiNetIsInterconnect(net)) continue;
    auto dims = DeclaredPackedDims(net.dtype, net.width, ctx);
    if (!dims) continue;
    for (const std::string& key : VpiDeclaredNetKeys(net, prefix)) {
      VpiHandle obj = FindObjectForFlatName(objects, key);
      if (obj == nullptr || obj->type != kVpiNet) continue;
      targets.push_back({obj, vpiNetBit, *dims});
    }
  }
}

std::vector<std::string> VariableBitKeys(const RtlirVariable& var,
                                         const std::string& key) {
  std::vector<std::string> keys{key};
  if (var.num_unpacked_dims == 0 || var.is_queue || var.is_dynamic ||
      var.is_assoc || var.unpacked_dims.size() != var.num_unpacked_dims) {
    return keys;
  }
  for (const RtlirUnpackedDim& dim : var.unpacked_dims) {
    std::vector<std::string> inner;
    for (const std::string& outer : keys) {
      for (int64_t i = dim.Low(); i < dim.Low() + dim.Size(); ++i) {
        inner.push_back(outer + "[" + std::to_string(i) + "]");
      }
    }
    keys = std::move(inner);
  }
  return keys;
}

std::vector<BitTarget> BitTargets(const RtlirModule* mod,
                                  const std::string& prefix,
                                  const VpiObjectMap& objects,
                                  SimContext& ctx) {
  InstancePrefixOverride scope(ctx.InstancePrefixOverride(),
                               prefix.empty() ? "" : prefix + ".");
  std::vector<BitTarget> targets;
  AddNetBitTargets(mod, prefix, objects, ctx, targets);
  for (const RtlirVariable& var : VpiDeclaredVariables(*mod)) {
    for (const std::string& key :
         VariableBitKeys(var, VpiFlatName(prefix, var.name))) {
      VpiHandle obj = FindObjectForFlatName(objects, key);
      if (obj == nullptr || !HasVarBits(*obj)) continue;
      auto dims = VarBitDims(*obj, var, ctx);
      if (dims) targets.push_back({obj, vpiRegBit, std::move(*dims)});
    }
  }
  return targets;
}

std::vector<int64_t> IndicesAtOffset(const PackedDims& dims, int64_t offset) {
  std::vector<int64_t> indices(dims.size());
  for (std::size_t k = dims.size(); k-- > 0;) {
    const int64_t kSize = dims[k].HighIndex() - dims[k].LowIndex() + 1;
    indices[k] = dims[k].IndexAtOffset(offset % kSize);
    offset /= kSize;
  }
  return indices;
}

void MakeVectorBits(const BitTarget& target, const VpiAttachBuild& build) {
  VpiObject* parent = target.parent;
  parent->packed_dims = target.dims;
  for (int64_t offset = PackedDimsWidth(target.dims) - 1; offset >= 0;
       --offset) {
    const std::vector<int64_t> kIndices = IndicesAtOffset(target.dims, offset);
    std::string suffix;
    for (int64_t index : kIndices) suffix += "[" + std::to_string(index) + "]";
    VpiObject* bit = build.alloc();
    bit->type = target.bit_type;
    bit->parent = parent;
    bit->var = parent->var;
    bit->net = parent->net;
    bit->bit_offset = static_cast<int>(offset);
    bit->size = 1;
    bit->index = static_cast<int>(kIndices.back());
    bit->name = build.keep(std::string(parent->name) + suffix);
    bit->full_name = parent->full_name + suffix;
    bit->index_expr = VpiIntConstant(kIndices.back(), build);
    bit->children.push_back(bit->index_expr);
    for (std::size_t k = kIndices.size() - 1; k-- > 0;) {
      bit->children.push_back(VpiIntConstant(kIndices[k], build));
    }
    parent->children.push_back(bit);
  }
}

}  // namespace

void AttachVectorBits(const RtlirDesign* design, const VpiObjectMap& objects,
                      SimContext& ctx, const VpiAttachBuild& build) {
  WalkInstancePaths(
      design, [&](const RtlirModule* mod, const std::string& prefix) {
        for (const BitTarget& target : BitTargets(mod, prefix, objects, ctx)) {
          MakeVectorBits(target, build);
        }
      });
}

void VpiMakeMemberBits(VpiObject& member, const PackedDims& dims,
                       const VpiAttachBuild& build) {
  const std::size_t kFirst = member.children.size();
  MakeVectorBits({&member, vpiRegBit, dims}, build);
  for (std::size_t k = kFirst; k < member.children.size(); ++k) {
    VpiObject* bit = member.children[k];
    bit->var = member.member_of->var;
    bit->bit_offset += static_cast<int>(member.member_offset);
  }
}

void VpiMakeVarBits(VpiObject& var, const DataType& type, uint32_t width,
                    SimContext& ctx, const VpiAttachBuild& build) {
  if (!HasVarBits(var)) return;
  if (auto dims = DeclaredPackedDims(&type, width, ctx)) {
    MakeVectorBits({&var, vpiRegBit, std::move(*dims)}, build);
  }
}

VpiObject* VpiBitAtOffset(const VpiObject& root, int64_t offset) {
  for (VpiObject* child : root.children) {
    if ((child->type == vpiNetBit || child->type == vpiRegBit) &&
        child->bit_offset == offset) {
      return child;
    }
  }
  return nullptr;
}

}  // namespace delta
