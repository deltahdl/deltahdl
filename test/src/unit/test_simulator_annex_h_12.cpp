#include <gtest/gtest.h>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_type.h"

using namespace delta;

namespace {

TEST(DpiOpenArrayCapacity, AnOpenArrayFormalIsAHandleUnderEveryDirection) {
  DpiArg formal;
  formal.name = "a";
  formal.type = DataTypeKind::kBit;
  formal.width = 8;
  for (const Direction kDirection :
       {Direction::kInput, Direction::kOutput, Direction::kInout}) {
    formal.direction = kDirection;
    EXPECT_EQ(DpiCTypeOfFormal(formal, true), "const svOpenArrayHandle");
  }
}

}  // namespace
