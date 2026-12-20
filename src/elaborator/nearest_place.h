#pragma once

#include <cstddef>
#include <optional>
#include <string_view>

#include "elaborator/rtlir_scopes.h"

namespace delta {

class NearestPlace {
 public:
  NearestPlace(std::string_view name, const GenBlockPrefixes& blocks)
      : name_(name), blocks_(blocks) {}

  const RtlirLoopIndex* TakeLoopIndex(const LoopIndicesByBlock& indices) {
    const RtlirLoopIndex* nearest = nullptr;
    for (std::size_t i = 0; i < blocks_.size(); ++i) {
      const auto kIndex = indices.find(blocks_[i]);
      if (kIndex == indices.end() || kIndex->second.name != name_) continue;
      depth_ = i + 1;
      nearest = &kIndex->second;
    }
    return nearest;
  }

  template <typename Items>
  const typename Items::value_type* TakeNearest(const Items& items) {
    const typename Items::value_type* nearest = nullptr;
    for (const auto& item : items) {
      if (item.name == name_ && IsNearer(item.gen_block_prefix))
        nearest = &item;
    }
    return nearest;
  }

  template <typename Items>
  const typename Items::value_type* TakeNearestStored(const Items& items) {
    const typename Items::value_type* nearest = nullptr;
    for (const auto& item : items) {
      if (item.name.ends_with(name_) &&
          IsNearer(item.name.substr(0, item.name.size() - name_.size())))
        nearest = &item;
    }
    return nearest;
  }

 private:
  bool IsNearer(std::string_view block) {
    const std::optional<std::size_t> kDepth = ScopeDepth(block, blocks_);
    if (kDepth <= depth_) return false;
    depth_ = kDepth;
    return true;
  }

  std::string_view name_;
  const GenBlockPrefixes& blocks_;
  std::optional<std::size_t> depth_;
};

}  // namespace delta
