#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string BoundedThroughAnUntypedFormal(const std::string& actual) {
  return "module m;\n"
         "  logic clk, a, b;\n"
         "  sequence s(x); a ##[1:x] b ##0 x[0]; endsequence\n"
         "  assert property (@(posedge clk) s(" +
         actual +
         "));\n"
         "endmodule\n";
}

TEST(RewriteItem, ASelectOfAFormalBoundToAnIntegerIsLegal) {
  ElabFixture f;
  Elaborate(BoundedThroughAnUntypedFormal("3"), f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RewriteItem,
     DISABLED_ASelectOfAFormalBoundToTheUnboundedMarkerIsReported) {
  ElabFixture f;
  Elaborate(BoundedThroughAnUntypedFormal("$"), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an actual of undefined type takes no operation "
                            "through its formal",
                            4, "F.4"));
}

}  // namespace
