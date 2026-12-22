#include <gtest/gtest.h>

#include <type_traits>
#include <vector>

#include "helpers_dpi_c_object.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_call.h"
#include "simulator/dpi_c_type.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

TEST(DpiCFunctionResult, TheResultTypesAreTheTenTheClauseLists) {
  const std::vector<DataTypeKind> kResults = {
      DataTypeKind::kByte,    DataTypeKind::kShortint, DataTypeKind::kInt,
      DataTypeKind::kLongint, DataTypeKind::kReal,     DataTypeKind::kShortreal,
      DataTypeKind::kChandle, DataTypeKind::kString,   DataTypeKind::kBit,
      DataTypeKind::kLogic};
  for (const DataTypeKind kKind : kResults) {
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

template <typename CType>
struct ResultInC {
  static inline CType returned{};

  static void Return(void (*)(), void**, void* result) {
    *static_cast<CType*>(result) = returned;
  }
};

template <typename CType>
DpiArgValue ResultOf(DataTypeKind type, CType returned) {
  ResultInC<CType>::returned = returned;
  std::vector<DpiArgValue> none;
  return CallInC({}, none, &ResultInC<CType>::Return, type);
}

template <typename CType>
CType ResultForC(DataTypeKind type, const DpiArgValue& value) {
  CType object{};
  DpiStoreResultInCObject(type, value, static_cast<void*>(&object));
  return object;
}

TEST(DpiCFunctionResult, EachResultIsReadAsTheCTypeItsTypeMapsTo) {
  int place = 0;
  EXPECT_EQ(ResultOf<char>(DataTypeKind::kByte, 'R').AsInt(), 82);
  EXPECT_EQ(ResultOf<short>(DataTypeKind::kShortint, -2100).AsInt(), -2100);
  EXPECT_EQ(ResultOf<int>(DataTypeKind::kInt, 90000).AsInt(), 90000);
  EXPECT_EQ(ResultOf<long long>(DataTypeKind::kLongint, 0x400'0000'0000LL)
                .AsLongint(),
            0x400'0000'0000LL);
  EXPECT_EQ(ResultOf<double>(DataTypeKind::kReal, 0.3).AsReal(), 0.3);
  EXPECT_EQ(ResultOf<float>(DataTypeKind::kShortreal, -0.5F).AsReal(), -0.5);
  EXPECT_EQ(ResultOf<void*>(DataTypeKind::kChandle, &place).AsChandle(),
            &place);
  EXPECT_EQ(ResultOf<const char*>(DataTypeKind::kString, "back").AsString(),
            "back");
  EXPECT_EQ(ResultOf<svBit>(DataTypeKind::kBit, sv_1).AsBit(), sv_1);
  EXPECT_EQ(ResultOf<svLogic>(DataTypeKind::kLogic, sv_x).AsLogic(), sv_x);
}

TEST(DpiCFunctionResult, AnExportsResultIsWrittenAsTheCTypeItsTypeMapsTo) {
  int place = 0;
  EXPECT_EQ(ResultForC<char>(DataTypeKind::kByte, DpiArgValue::FromInt(83)),
            'S');
  EXPECT_EQ(
      ResultForC<short>(DataTypeKind::kShortint, DpiArgValue::FromInt(-2200)),
      -2200);
  EXPECT_EQ(ResultForC<int>(DataTypeKind::kInt, DpiArgValue::FromInt(91000)),
            91000);
  EXPECT_EQ(ResultForC<long long>(DataTypeKind::kLongint,
                                  DpiArgValue::FromLongint(-0x800'0000'0000LL)),
            -0x800'0000'0000LL);
  EXPECT_EQ(ResultForC<double>(DataTypeKind::kReal, DpiArgValue::FromReal(0.7)),
            0.7);
  EXPECT_EQ(
      ResultForC<float>(DataTypeKind::kShortreal, DpiArgValue::FromReal(0.7)),
      0.7F);
  EXPECT_EQ(ResultForC<void*>(DataTypeKind::kChandle,
                              DpiArgValue::FromChandle(&place)),
            &place);
  EXPECT_STREQ(ResultForC<const char*>(DataTypeKind::kString,
                                       DpiArgValue::FromString("done")),
               "done");
  EXPECT_EQ(ResultForC<svBit>(DataTypeKind::kBit, DpiArgValue::FromBit(sv_1)),
            sv_1);
  EXPECT_EQ(
      ResultForC<svLogic>(DataTypeKind::kLogic, DpiArgValue::FromLogic(sv_z)),
      sv_z);
}

TEST(DpiCFunctionResult, AVoidFunctionWritesNoResult) {
  int untouched = 7;
  DpiStoreResultInCObject(DataTypeKind::kVoid, DpiArgValue::FromInt(3),
                          &untouched);
  EXPECT_EQ(untouched, 7);
}

}  // namespace
