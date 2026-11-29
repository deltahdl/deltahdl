#include <gtest/gtest.h>

#include <cstdint>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_type.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

DpiArg Formal(DataTypeKind type, Direction direction, uint32_t width = 0) {
  DpiArg formal;
  formal.name = "a";
  formal.type = type;
  formal.direction = direction;
  formal.width = width;
  return formal;
}

TEST(DpiPassingByValue, OnlyASmallInputIsPassedByValue) {
  EXPECT_TRUE(DpiFormalIsPassedByValue(
      Formal(DataTypeKind::kInt, Direction::kInput), false));
  EXPECT_TRUE(DpiFormalIsPassedByValue(
      Formal(DataTypeKind::kReal, Direction::kInput), false));
  EXPECT_TRUE(DpiFormalIsPassedByValue(
      Formal(DataTypeKind::kLogic, Direction::kInput, 1), false));
  EXPECT_TRUE(DpiFormalIsPassedByValue(
      Formal(DataTypeKind::kChandle, Direction::kInput), false));
  EXPECT_TRUE(DpiFormalIsPassedByValue(
      Formal(DataTypeKind::kString, Direction::kInput), false));
  EXPECT_FALSE(DpiFormalIsPassedByValue(
      Formal(DataTypeKind::kInt, Direction::kOutput), false));
  EXPECT_FALSE(DpiFormalIsPassedByValue(
      Formal(DataTypeKind::kInt, Direction::kInout), false));
  EXPECT_FALSE(DpiFormalIsPassedByValue(
      Formal(DataTypeKind::kBit, Direction::kInput, 8), false));
  EXPECT_FALSE(DpiFormalIsPassedByValue(
      Formal(DataTypeKind::kInt, Direction::kInput), true));
}

TEST(DpiPassingByValue, TheUserProvidesTheEquivalentCType) {
  EXPECT_EQ(
      DpiCTypeOfFormal(Formal(DataTypeKind::kInt, Direction::kInput), false),
      "const int");
  EXPECT_EQ(
      DpiCTypeOfFormal(Formal(DataTypeKind::kReal, Direction::kInput), false),
      "const double");
  EXPECT_EQ(DpiCTypeOfFormal(Formal(DataTypeKind::kLogic, Direction::kInput, 1),
                             false),
            "const svLogic");
  EXPECT_EQ(
      DpiCTypeOfFormal(Formal(DataTypeKind::kString, Direction::kInput), false),
      "const char*");
}

TEST(DpiPassingByValue, TheResultIsReturnedByValueAsItsCType) {
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kInt), "int");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kReal), "double");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kBit), "svBit");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kString), "const char*");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kChandle), "void*");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kVoid), "void");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kInteger), "");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kStruct), "");
}

}  // namespace
