#include "elaborator/nearest_declaration.h"

#include <cstddef>
#include <optional>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"

namespace delta {

namespace {

class NearestPlace {
 public:
  NearestPlace(std::string_view name, const GenBlockPrefixes& blocks)
      : name_(name), blocks_(blocks) {}

  template <typename Item>
  const Item* TakeNearest(const std::vector<Item>& items) {
    const Item* nearest = nullptr;
    for (const Item& item : items) {
      if (item.name == name_ && IsNearer(item.gen_block_prefix))
        nearest = &item;
    }
    return nearest;
  }

  template <typename Item>
  const Item* TakeNearestStored(const std::vector<Item>& items) {
    const Item* nearest = nullptr;
    for (const Item& item : items) {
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

}  // namespace

std::string_view StoredName(const NearestDeclaration& named,
                            std::string_view written) {
  if (named.variable != nullptr) return named.variable->name;
  return named.net != nullptr ? named.net->name : written;
}

const RtlirParamDecl* NearestParam(std::string_view name,
                                   const RtlirModule& mod,
                                   const GenBlockPrefixes& blocks) {
  NearestPlace place(name, blocks);
  place.TakeNearest(mod.loop_indices);
  return place.TakeNearest(mod.params);
}

NearestDeclaration NearestDeclarationOf(std::string_view name,
                                        const RtlirModule& mod,
                                        const GenBlockPrefixes& blocks) {
  NearestPlace place(name, blocks);
  NearestDeclaration nearest;
  nearest.loop_index = place.TakeNearest(mod.loop_indices);
  for (const std::vector<RtlirParamDecl>* params :
       {&mod.params, &mod.specparams}) {
    if (const RtlirParamDecl* param = place.TakeNearest(*params))
      nearest = {.loop_index = nullptr,
                 .param = param,
                 .variable = nullptr,
                 .net = nullptr};
  }
  if (const RtlirVariable* variable = place.TakeNearestStored(mod.variables))
    nearest = {.loop_index = nullptr,
               .param = nullptr,
               .variable = variable,
               .net = nullptr};
  if (const RtlirNet* net = place.TakeNearestStored(mod.nets))
    nearest = {.loop_index = nullptr,
               .param = nullptr,
               .variable = nullptr,
               .net = net};
  return nearest;
}

}  // namespace delta
