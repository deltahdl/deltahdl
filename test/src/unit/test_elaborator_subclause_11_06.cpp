#include <gtest/gtest.h>

#include "fixture_elaborator.h"

using namespace delta;

namespace {

TEST(AdditionBitLength, AssignmentToWiderLhsIsAcceptedByElaborator) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  logic [15:0] a, b;\n"
             "  logic [16:0] sumB;\n"
             "  initial sumB = a + b;\n"
             "endmodule\n"));
}

}  // namespace
