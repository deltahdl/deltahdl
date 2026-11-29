#include <gtest/gtest.h>

#include "fixture_preprocessor.h"
#include "helpers_reported_error.h"

namespace {

TEST(CompilerDirectiveSet, AnUnlistedUndefinedNameIsNotADirective) {
  PreprocFixture f;
  Preprocess("`not_a_listed_directive\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "undefined macro 'not_a_listed_directive'", 1,
                            "22.5.1"));
}

}  // namespace
