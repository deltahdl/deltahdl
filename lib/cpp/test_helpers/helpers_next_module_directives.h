#pragma once

#include <gtest/gtest.h>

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
