#pragma once

#include <string>
#include <string_view>
#include <vector>

#include "parser/ast_module.h"
#include "parser/ast_specify.h"

using namespace delta;

inline void AddDeclaredSpecparamName(std::vector<std::string>& names,
                                     std::string_view name) {
  if (name.empty()) return;
  for (const auto& seen : names) {
    if (seen == name) return;
  }
  names.emplace_back(name);
}

inline std::vector<std::string> DeclaredSpecparamNames(const ModuleDecl& mod) {
  std::vector<std::string> names;
  for (const auto* item : mod.items) {
    if (item == nullptr) continue;
    if (item->kind == ModuleItemKind::kSpecparam) {
      AddDeclaredSpecparamName(names, item->name);
      continue;
    }
    if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
    for (const auto* si : item->specify_items) {
      if (si != nullptr && si->kind == SpecifyItemKind::kSpecparam &&
          !si->is_pathpulse) {
        AddDeclaredSpecparamName(names, si->param_name);
      }
    }
  }
  return names;
}
