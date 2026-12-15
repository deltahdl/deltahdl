#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include "fixture_vpi_run.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

using VpiRunLookup = VpiDesignRun;

TEST_F(VpiRunLookup, ByGivesTheObjectOfTheName) {
  Run("module top; logic x; endmodule\n");

  EXPECT_STREQ(vpi_get_str(vpiFullName, By("top.x")), "top.x");
}

TEST_F(VpiRunLookup, ByFailsTheCaseWhenNothingHasTheName) {
  Run("module top; logic x; endmodule\n");

  EXPECT_NONFATAL_FAILURE(By("top.z"), "nothing in the design is named top.z");
}

}  // namespace
}  // namespace delta
