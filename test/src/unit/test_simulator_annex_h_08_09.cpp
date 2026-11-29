#include <gtest/gtest.h>

#include <type_traits>
#include <vector>

#include "parser/ast_type.h"
#include "simulator/dpi_c_type.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

TEST(DpiCFunctionResult, TheResultTypesAreTheTenTheClauseLists) {
  const std::vector<DataTypeKind> kExpected = {
      DataTypeKind::kByte,    DataTypeKind::kShortint, DataTypeKind::kInt,
      DataTypeKind::kLongint, DataTypeKind::kReal,     DataTypeKind::kShortreal,
      DataTypeKind::kChandle, DataTypeKind::kString,   DataTypeKind::kBit,
      DataTypeKind::kLogic};
  EXPECT_EQ(DpiResultTypes(), kExpected);
  for (const DataTypeKind kKind : DpiResultTypes()) {
    EXPECT_TRUE(DpiTypeMayBeAResult(kKind));
    EXPECT_FALSE(DpiCTypeOfResult(kKind).empty());
  }
  EXPECT_FALSE(DpiTypeMayBeAResult(DataTypeKind::kInteger));
  EXPECT_FALSE(DpiTypeMayBeAResult(DataTypeKind::kTime));
  EXPECT_FALSE(DpiTypeMayBeAResult(DataTypeKind::kStruct));
  EXPECT_FALSE(DpiTypeMayBeAResult(DataTypeKind::kEvent));
}

TEST(DpiCFunctionResult, EachResultIsReturnedAsItsTableType) {
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kByte), "char");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kShortint), "short int");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kLongint), "long long");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kShortreal), "float");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kChandle), "void*");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kString), "const char*");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kBit), "svBit");
  EXPECT_EQ(DpiCTypeOfResult(DataTypeKind::kLogic), "svLogic");
  EXPECT_TRUE((std::is_same<svBit, unsigned char>::value));
  EXPECT_TRUE((std::is_same<svLogic, unsigned char>::value));
  const svLogic kCodes[] = {sv_0, sv_1, sv_z, sv_x};
  EXPECT_EQ(kCodes[0], 0);
  EXPECT_EQ(kCodes[3], 3);
}

}  // namespace
