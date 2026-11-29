#pragma once

#include <gtest/gtest.h>

#include <string>

#include "fixture_preprocessor.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

class ResetallPlacement : public ::testing::Test {
 protected:
  void Run(const std::string& src) {
    auto fid = f_.mgr.AddFile("<test>", src);
    pp_.Preprocess(fid);
  }

  bool ReportedAt(int line) const {
    return ReportedError(f_.diag.Diagnostics(),
                         "`resetall illegal inside a design element", line,
                         "22.3");
  }

  bool Accepted() const { return !f_.diag.HasErrors(); }

  PreprocFixture f_;
  Preprocessor pp_{f_.mgr, f_.diag, {}};
};
