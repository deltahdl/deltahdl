#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "common/types.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

inline constexpr std::string_view kNextModuleName = "next_m";

inline ModuleDirectives NextModuleDirectives(Preprocessor& pp,
                                             SourceManager& mgr) {
  std::string next = "module ";
  next.append(kNextModuleName).append(";\nendmodule\n");
  pp.Preprocess(mgr.AddFile("<next>", next));
  const auto& recorded = pp.ModuleDirectivesList();
  if (recorded.empty() || recorded.back().module != kNextModuleName) {
    ADD_FAILURE() << "the module read after the source was not recorded";
    return {};
  }
  return recorded.back();
}

inline bool NextModuleIsACell(Preprocessor& pp, SourceManager& mgr) {
  size_t cells_before = pp.CellModuleNames().size();
  NextModuleDirectives(pp, mgr);
  const auto& cells = pp.CellModuleNames();
  return cells.size() == cells_before + 1 && cells.back() == kNextModuleName;
}
