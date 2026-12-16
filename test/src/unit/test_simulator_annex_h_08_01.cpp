#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_type.h"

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

std::vector<DataTypeKind> SmallTypes() {
  return {DataTypeKind::kByte,    DataTypeKind::kShortint,
          DataTypeKind::kInt,     DataTypeKind::kLongint,
          DataTypeKind::kReal,    DataTypeKind::kShortreal,
          DataTypeKind::kBit,     DataTypeKind::kLogic,
          DataTypeKind::kChandle, DataTypeKind::kString};
}

TEST(DpiPassingOverview, ArgumentsAreGenerallyPassedBySomeFormOfReference) {
  for (const DataTypeKind kKind : SmallTypes()) {
    EXPECT_EQ(
        DpiPassingModeOfFormal(Formal(kKind, Direction::kInput, 1), false),
        DpiPassingMode::kByValue);
    EXPECT_EQ(
        DpiPassingModeOfFormal(Formal(kKind, Direction::kOutput, 1), false),
        DpiPassingMode::kByReference);
    EXPECT_EQ(
        DpiPassingModeOfFormal(Formal(kKind, Direction::kInout, 1), false),
        DpiPassingMode::kByReference);
  }
  EXPECT_EQ(DpiPassingModeOfFormal(
                Formal(DataTypeKind::kLogic, Direction::kInput, 16), false),
            DpiPassingMode::kByReference);
  EXPECT_EQ(DpiPassingModeOfFormal(
                Formal(DataTypeKind::kInt, Direction::kInput), true),
            DpiPassingMode::kByHandle);
}

TEST(DpiPassingOverview, TheResultIsRestrictedToSmallValuesAndReturnedByValue) {
  for (const DataTypeKind kKind : SmallTypes()) {
    EXPECT_TRUE(DpiTypeMayBeAResult(kKind));
    EXPECT_FALSE(DpiCTypeOfResult(kKind).empty());
  }
  EXPECT_TRUE(DpiTypeMayBeAResult(DataTypeKind::kVoid));
  EXPECT_FALSE(DpiTypeMayBeAResult(DataTypeKind::kInteger));
  EXPECT_FALSE(DpiTypeMayBeAResult(DataTypeKind::kTime));
  EXPECT_FALSE(DpiTypeMayBeAResult(DataTypeKind::kStruct));
  EXPECT_TRUE(DpiCTypeOfResult(DataTypeKind::kStruct).empty());
}

}  // namespace
