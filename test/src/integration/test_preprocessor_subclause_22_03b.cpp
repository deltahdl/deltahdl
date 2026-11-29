#include <gtest/gtest.h>

#include "fixture_resetall_placement.h"
#include "helpers_include_test_dir.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST_F(ResetallPlacement, FromAFileIncludedInsideAModule) {
  IncludeTestDir tmp;
  tmp.WriteFile("reset.svh", "`resetall\n");
  auto fid = f_.mgr.AddFile((tmp.dir / "top.sv").string(),
                            "module m;\n`include \"reset.svh\"\nendmodule\n");
  pp_.Preprocess(fid);
  EXPECT_TRUE(ReportedAt(1));
}

}  // namespace
