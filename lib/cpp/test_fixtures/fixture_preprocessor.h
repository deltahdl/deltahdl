#pragma once

#include <string>
#include <utility>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

struct PreprocFixture {
  SourceManager mgr;
  ReadTrackedDiagEngine diag{mgr};
  Diagnosed diagnosed{diag};
};

inline std::string Preprocess(const std::string& src, PreprocFixture& f,
                              PreprocConfig config = {}) {
  auto fid = f.mgr.AddFile("<test>", src);
  Preprocessor pp(f.mgr, f.diag, std::move(config));
  return pp.Preprocess(fid);
}
