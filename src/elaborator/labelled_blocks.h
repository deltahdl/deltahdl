#pragma once

#include <string_view>
#include <vector>

#include "parser/ast_module.h"

namespace delta {

struct LabelledBlock {
  const std::vector<ModuleItem*>* items = nullptr;
  std::string_view index = {};
  bool is_loop = false;
};

std::vector<LabelledBlock> BlocksLabelled(const ModuleItem& construct,
                                          std::string_view name);

}  // namespace delta
