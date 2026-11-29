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

TEST(DpiPassingByReference, AReferenceIsAPointerToTheTypeOrItsCanonicalForm) {
  EXPECT_EQ(DpiReferentOfFormal(Formal(DataTypeKind::kInt, Direction::kOutput)),
            DpiReferent::kActualDataObject);
  EXPECT_EQ(
      DpiCTypeOfFormal(Formal(DataTypeKind::kInt, Direction::kOutput), false),
      "int*");
  EXPECT_EQ(
      DpiCTypeOfFormal(Formal(DataTypeKind::kReal, Direction::kInout), false),
      "double*");
  EXPECT_EQ(DpiCTypeOfFormal(Formal(DataTypeKind::kChandle, Direction::kInout),
                             false),
            "void**");
  EXPECT_EQ(DpiCTypeOfFormal(Formal(DataTypeKind::kString, Direction::kOutput),
                             false),
            "const char**");
  EXPECT_EQ(
      DpiReferentOfFormal(Formal(DataTypeKind::kBit, Direction::kOutput, 8)),
      DpiReferent::kCanonicalDataObject);
  EXPECT_EQ(DpiCTypeOfFormal(Formal(DataTypeKind::kBit, Direction::kOutput, 8),
                             false),
            "svBitVecVal*");
  EXPECT_EQ(DpiCTypeOfFormal(
                Formal(DataTypeKind::kLogic, Direction::kInout, 40), false),
            "svLogicVecVal*");
  EXPECT_EQ(
      DpiReferentOfFormal(Formal(DataTypeKind::kLogic, Direction::kInput, 40)),
      DpiReferent::kCanonicalDataObject);
  EXPECT_EQ(DpiCTypeOfFormal(
                Formal(DataTypeKind::kLogic, Direction::kInput, 40), false),
            "const svLogicVecVal*");
  EXPECT_EQ(
      DpiReferentOfFormal(Formal(DataTypeKind::kInteger, Direction::kInput)),
      DpiReferent::kCanonicalDataObject);
}

TEST(DpiPassingByReference, AReferenceIsNotToBeKeptAcrossCalls) {
  EXPECT_FALSE(DpiReferenceOutlivesTheCall());
  EXPECT_EQ(DpiSideOwningACopyKeptAcrossCalls(), DpiMemorySide::kC);
}

}  // namespace
