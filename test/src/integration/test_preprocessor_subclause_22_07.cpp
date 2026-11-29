#include <gtest/gtest.h>

#include "fixture_preprocessor.h"
#include "helpers_include_test_dir.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

TEST(Preprocessor, Timescale_ReachingAModuleThroughAnIncludeIsRejected) {
  IncludeTestDir tmp;
  tmp.WriteFile("ts.svh", "`timescale 1us / 1ns\n");
  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "module m;\n`include \"ts.svh\"\nendmodule\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 1,
                            "22.7"));
}
