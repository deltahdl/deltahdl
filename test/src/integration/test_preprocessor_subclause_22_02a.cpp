#include <gtest/gtest.h>

#include <utility>

#include "fixture_preprocessor.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

TEST(Preprocessor, MacroExpansionWithinIncludeDirective) {
  PreprocFixture f;
  PreprocConfig cfg;
  cfg.defines = {{"MY_FILE", "\"nonexistent.svh\""}};
  Preprocess("`include `MY_FILE\n", f, std::move(cfg));

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot find include file 'nonexistent.svh'", 1,
                            ""));
}
