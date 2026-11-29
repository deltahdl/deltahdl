#pragma once

#include <cstdint>
#include <string>

#include "fixture_simulator.h"
#include "helpers_preprocess_and_get.h"
#include "preprocessor/preprocessor.h"

struct DesignRun {
  SimFixture f;
  Preprocessor pp{f.mgr, f.diag, {}};
  uint64_t result = 0;

  explicit DesignRun(const std::string& src) {
    result = RunPreprocessedSim(f, f.mgr.AddFile("<test>", src), "result", pp);
  }

  DesignRun(const std::string& path, const std::string& src) {
    result = RunPreprocessedSim(f, f.mgr.AddFile(path, src), "result", pp);
  }
};
