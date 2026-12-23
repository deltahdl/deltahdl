#include <gtest/gtest.h>

#include <cstdint>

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

TEST(DpiUnpackedArrayLayout, AnElementIsSizeofItsCType) {
  EXPECT_EQ(DpiCElementBytes(Formal(DataTypeKind::kByte, Direction::kInput)),
            1U);
  EXPECT_EQ(DpiCElementBytes(Formal(DataTypeKind::kInt, Direction::kInput)),
            sizeof(int));
  EXPECT_EQ(DpiCElementBytes(Formal(DataTypeKind::kLongint, Direction::kInput)),
            sizeof(long long));
  EXPECT_EQ(
      DpiCElementBytes(Formal(DataTypeKind::kShortreal, Direction::kInput)),
      sizeof(float));
  EXPECT_EQ(
      DpiCElementBytes(Formal(DataTypeKind::kLogic, Direction::kInput, 18)),
      sizeof(SvLogicVecVal));
  EXPECT_EQ(DpiCElementBytes(Formal(DataTypeKind::kBit, Direction::kInput, 64)),
            2 * sizeof(SvBitVecVal));
  EXPECT_EQ(DpiCElementBytes(Formal(DataTypeKind::kInteger, Direction::kInput)),
            sizeof(SvLogicVecVal));
}

TEST(DpiUnpackedArrayLayout, AnOpenArrayIsPassedByHandleInstead) {
  EXPECT_EQ(
      DpiCTypeOfFormal(Formal(DataTypeKind::kInt, Direction::kInput), true),
      "const svOpenArrayHandle");
  EXPECT_EQ(DpiCTypeOfFormal(
                Formal(DataTypeKind::kLogic, Direction::kOutput, 18), true),
            "const svOpenArrayHandle");
}

TEST(DpiUnpackedArrayLayout, AScalarIsAByteAndATypeOutsideTheTableHasNoSize) {
  for (DataTypeKind k :
       {DataTypeKind::kBit, DataTypeKind::kLogic, DataTypeKind::kReg}) {
    EXPECT_EQ(DpiCElementBytes(Formal(k, Direction::kInput)),
              sizeof(unsigned char));
  }
  EXPECT_EQ(
      DpiCElementBytes(Formal(DataTypeKind::kRealtime, Direction::kInput)),
      sizeof(double));
  EXPECT_EQ(DpiCElementBytes(Formal(DataTypeKind::kEvent, Direction::kInput)),
            0U);
}

}  // namespace
