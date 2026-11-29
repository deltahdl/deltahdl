#pragma once

#include <cstdint>
#include <string_view>

#include "elaborator/rtlir.h"

using namespace delta;

inline const RtlirModule* FirstChild(const RtlirModule* mod) {
  if (mod == nullptr || mod->children.empty()) return nullptr;
  return mod->children[0].resolved;
}

inline int64_t ParamValue(const RtlirModule* mod, std::string_view name) {
  if (mod == nullptr) return -1;
  for (const auto& p : mod->params) {
    if (p.name == name) return p.resolved_value;
  }
  return -1;
}
