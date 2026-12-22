#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_c_object.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_type.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

DpiArg Formal(DataTypeKind type, Direction direction, bool is_unsigned,
              uint32_t width = 0) {
  DpiArg formal;
  formal.name = "a";
  formal.type = type;
  formal.direction = direction;
  formal.is_unsigned = is_unsigned;
  formal.width = width;
  return formal;
}

TEST(DpiBasicTypes, EachBasicTypeMapsToItsCType) {
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kByte, false), "char");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kShortint, false), "short int");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kInt, false), "int");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kLongint, false), "long long");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kReal, false), "double");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kShortreal, false), "float");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kChandle, false), "void*");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kString, false), "const char*");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kBit, false), "unsigned char");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kLogic, false), "unsigned char");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kReg, false), "unsigned char");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kStruct, false), "");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kEvent, false), "");
}

TEST(DpiBasicTypes, TheUnsignedIntegerTypesMapToTheUnsignedCTypes) {
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kByte, true), "unsigned char");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kShortint, true),
            "unsigned short");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kInt, true), "unsigned int");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kLongint, true),
            "unsigned long long");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kReal, true), "double");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kBit, true), "unsigned char");
  EXPECT_EQ(DpiCTypeOfBasicType(DataTypeKind::kString, true), "const char*");
}

TEST(DpiBasicTypes, AnUnsignedByteInputIsNotABitVectorOfEight) {
  EXPECT_EQ(DpiCTypeOfFormal(
                Formal(DataTypeKind::kByte, Direction::kInput, true), false),
            "const unsigned char");
  EXPECT_EQ(DpiCTypeOfFormal(
                Formal(DataTypeKind::kBit, Direction::kInput, false, 8), false),
            "const svBitVecVal*");
  EXPECT_EQ(
      DpiCTypeOfFormal(Formal(DataTypeKind::kShortint, Direction::kInput, true),
                       false),
      "const unsigned short");
  EXPECT_EQ(
      DpiCTypeOfFormal(Formal(DataTypeKind::kBit, Direction::kInput, false, 16),
                       false),
      "const svBitVecVal*");
  EXPECT_EQ(DpiCTypeOfFormal(
                Formal(DataTypeKind::kByte, Direction::kInput, false), false),
            "const char");
}

TEST(DpiBasicTypes, AnUnsignedByteOutputIsNotABitVectorOfEight) {
  EXPECT_EQ(DpiCTypeOfFormal(
                Formal(DataTypeKind::kByte, Direction::kOutput, true), false),
            "unsigned char*");
  EXPECT_EQ(
      DpiCTypeOfFormal(Formal(DataTypeKind::kBit, Direction::kOutput, false, 8),
                       false),
      "svBitVecVal*");
  EXPECT_EQ(DpiCTypeOfFormal(
                Formal(DataTypeKind::kLongint, Direction::kInout, true), false),
            "unsigned long long*");
  EXPECT_EQ(DpiCTypeOfFormal(
                Formal(DataTypeKind::kInt, Direction::kInout, true), false),
            "unsigned int*");
}

template <typename CType>
struct ObjectInC {
  static inline CType arrived{};
  static inline CType leaving{};

  static void Exchange(void (*)(), void** objects, void*) {
    auto* object = static_cast<CType*>(objects[0]);
    arrived = *object;
    *object = leaving;
  }
};

template <typename CType>
DpiArgValue Exchanged(DataTypeKind type, const DpiArgValue& sent, CType arrives,
                      CType leaves) {
  ObjectInC<CType>::leaving = leaves;
  std::vector<DpiArgValue> args = {sent};
  CallInC({CFormal("a", type, Direction::kInout)}, args,
          &ObjectInC<CType>::Exchange);
  EXPECT_EQ(ObjectInC<CType>::arrived, arrives) << static_cast<int>(type);
  EXPECT_EQ(args[0].type, type) << static_cast<int>(type);
  return args[0];
}

TEST(DpiBasicTypes, EachNumericTypeCrossesAsAnObjectOfItsCType) {
  constexpr long long kWide = 0x100'0000'0000LL;
  EXPECT_EQ(Exchanged<char>(DataTypeKind::kByte, DpiArgValue::FromInt(-5),
                            static_cast<char>(-5), 'A')
                .AsInt(),
            65);
  EXPECT_EQ(Exchanged<short>(DataTypeKind::kShortint, DpiArgValue::FromInt(300),
                             300, -301)
                .AsInt(),
            -301);
  EXPECT_EQ(Exchanged<int>(DataTypeKind::kInt, DpiArgValue::FromInt(-70000),
                           -70000, 70001)
                .AsInt(),
            70001);
  EXPECT_EQ(
      Exchanged<long long>(DataTypeKind::kLongint,
                           DpiArgValue::FromLongint(kWide), kWide, -kWide - 1)
          .AsLongint(),
      -kWide - 1);
  EXPECT_EQ(Exchanged<double>(DataTypeKind::kReal, DpiArgValue::FromReal(0.1),
                              0.1, -2.7)
                .AsReal(),
            -2.7);
  EXPECT_EQ(Exchanged<double>(DataTypeKind::kRealtime,
                              DpiArgValue::FromReal(1.3), 1.3, 4.9)
                .AsReal(),
            4.9);
  EXPECT_EQ(Exchanged<float>(DataTypeKind::kShortreal,
                             DpiArgValue::FromReal(0.1), 0.1F, -1.5F)
                .AsReal(),
            -1.5);
}

TEST(DpiBasicTypes, AChandleAndTheScalarsCrossAsObjectsOfTheirCTypes) {
  int first = 0;
  int second = 0;
  EXPECT_EQ(Exchanged<void*>(DataTypeKind::kChandle,
                             DpiArgValue::FromChandle(&first), &first, &second)
                .AsChandle(),
            &second);
  EXPECT_EQ(Exchanged<svBit>(DataTypeKind::kBit, DpiArgValue::FromBit(sv_1),
                             sv_1, sv_0)
                .AsBit(),
            sv_0);
  EXPECT_EQ(Exchanged<svLogic>(DataTypeKind::kLogic,
                               DpiArgValue::FromLogic(sv_z), sv_z, sv_x)
                .AsLogic(),
            sv_x);
  EXPECT_EQ(Exchanged<svLogic>(DataTypeKind::kReg, DpiArgValue::FromLogic(sv_x),
                               sv_x, sv_z)
                .AsLogic(),
            sv_z);
}

}  // namespace
