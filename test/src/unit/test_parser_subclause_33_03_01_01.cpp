#include <gtest/gtest.h>

#include "common/diagnostic.h"
#include "fixture_mapped_unit.h"
#include "helpers_reported_error.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"

using namespace delta;

namespace {

TEST(ClaimOfOneSourceFile, TwoLibrariesClaimingAFileAlikeIsReportedAtTheFirst) {
  MappedUnit run(
      "// Both declarations end with a wildcarded file name.\n"
      "library aLib rtl/*.v;\n"
      "library bLib rtl/*.v;\n");
  EXPECT_FALSE(run.Tag("module m; endmodule\n", {{1, "a.v"}}));
  EXPECT_TRUE(ReportedError(run.diag.Diagnostics(),
                            "source description claimed by more than one "
                            "library (aLib, bLib): a.v",
                            2, "33.3.1.1"));
  EXPECT_EQ(run.unit->modules[0]->library, "");
}

TEST(ClaimOfOneSourceFile, AFileNamedOutrightGoesToThatLibraryOverAWildcard) {
  MappedUnit run(
      "library bLib rtl/*.v;\n"
      "library aLib rtl/a.v;\n");
  EXPECT_TRUE(run.Tag("module m; endmodule\n", {{1, "a.v"}}));
  EXPECT_TRUE(run.diag.Diagnostics().empty());
  EXPECT_EQ(run.unit->modules[0]->library, "aLib");
}

}  // namespace
