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

bool NamesAType(const NearestDeclaration& named) {
  return named.type != nullptr ||
         (named.param != nullptr && named.param->is_type_param);
}

bool NamesAValue(const NearestDeclaration& named) {
  return !NamesAType(named) &&
         (named.loop_index != nullptr || named.param != nullptr ||
          named.variable != nullptr || named.net != nullptr ||
          named.imported != nullptr);
}

void RecordBlockType(std::string_view name, const GenBlockPrefixes& blocks,
                     RtlirModule& mod) {
  if (blocks.empty()) return;
  mod.block_types.push_back({.gen_block_prefix = blocks.back(), .name = name});
}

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
  place.TakeNearest(mod.block_types);
  place.TakeNearest(mod.block_imported_names);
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
    if (const RtlirParamDecl* param = place.TakeNearest(*params)) {
      nearest = NearestDeclaration();
      nearest.param = param;
    }
  }
  if (const RtlirVariable* variable = place.TakeNearestStored(mod.variables)) {
    nearest = NearestDeclaration();
    nearest.variable = variable;
  }
  if (const RtlirNet* net = place.TakeNearestStored(mod.nets)) {
    nearest = NearestDeclaration();
    nearest.net = net;
  }
  if (const RtlirBlockType* type = place.TakeNearest(mod.block_types)) {
    nearest = NearestDeclaration();
    nearest.type = type;
  }
  if (const RtlirImportedName* imported =
          place.TakeNearest(mod.block_imported_names)) {
    nearest = NearestDeclaration();
    nearest.imported = imported;
  }
  return nearest;
}

}  // namespace delta
