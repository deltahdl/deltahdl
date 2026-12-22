#include <gtest/gtest.h>

#include <vector>

#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_c_object.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

struct Reading {
  char flag;
  double level;
};

struct Record {
  char tag;
  int count;
  svLogicVecVal state[2];
  short samples[3];
  Reading reading;
  long long total;
};

DpiArg ReadingFormal() {
  return StructFormal(
      "reading", {CFormal("flag", DataTypeKind::kByte, Direction::kInout),
                  CFormal("level", DataTypeKind::kReal, Direction::kInout)});
}

DpiArg RecordFormal() {
  return StructFormal(
      "record", {CFormal("tag", DataTypeKind::kByte, Direction::kInout),
                 CFormal("count", DataTypeKind::kInt, Direction::kInout),
                 PackedFormal(DataTypeKind::kLogic, 40),
                 SizedFormal(CFormal("samples", DataTypeKind::kShortint,
                                     Direction::kInout),
                             {{0, 2}}),
                 ReadingFormal(),
                 CFormal("total", DataTypeKind::kLongint, Direction::kInout)});
}

DpiArgValue ReadingValue(int flag, double level) {
  return WholeValue(DataTypeKind::kStruct,
                    {DpiArgValue::FromInt(flag), DpiArgValue::FromReal(level)});
}

TEST(DpiUnpackedAggregates, EachMemberLiesWhereTheCCompilerPutsIt) {
  std::vector<DpiArgValue> args = {WholeValue(
      DataTypeKind::kStruct,
      {DpiArgValue::FromInt('T'), DpiArgValue::FromInt(-9),
       DpiArgValue::FromLogicVecWords({{0xAABBCCDDU, 0x1U}, {0x11U, 0x10U}}, 40,
                                      DataTypeKind::kLogic),
       WholeValue(DataTypeKind::kShortint,
                  {DpiArgValue::FromInt(-1), DpiArgValue::FromInt(2),
                   DpiArgValue::FromInt(-3)}),
       ReadingValue('f', 0.7), DpiArgValue::FromLongint(0x2'0000'0000LL)})};
  CallInC({RecordFormal()}, args, [](void (*)(), void** objects, void*) {
    auto* record = static_cast<Record*>(objects[0]);
    EXPECT_EQ(record->tag, 'T');
    EXPECT_EQ(record->count, -9);
    EXPECT_EQ(record->state[0].aval, 0xAABBCCDDU);
    EXPECT_EQ(record->state[0].bval, 0x1U);
    EXPECT_EQ(record->state[1].aval, 0x11U);
    EXPECT_EQ(record->state[1].bval, 0x10U);
    EXPECT_EQ(record->samples[0], -1);
    EXPECT_EQ(record->samples[1], 2);
    EXPECT_EQ(record->samples[2], -3);
    EXPECT_EQ(record->reading.flag, 'f');
    EXPECT_EQ(record->reading.level, 0.7);
    EXPECT_EQ(record->total, 0x2'0000'0000LL);
    record->tag = 'U';
    record->count = 12;
    record->state[1] = {0x21U, 0x20U};
    record->samples[1] = -20;
    record->reading.level = -4.2;
    record->total = -0x4'0000'0000LL;
  });
  ASSERT_EQ(args[0].elements.size(), 6U);
  EXPECT_EQ(args[0].elements[0].AsInt(), 'U');
  EXPECT_EQ(args[0].elements[1].AsInt(), 12);
  ExpectCanonicalWords(args[0].elements[2],
                       {{0xAABBCCDDU, 0x1U}, {0x21U, 0x20U}});
  ASSERT_EQ(args[0].elements[3].elements.size(), 3U);
  EXPECT_EQ(args[0].elements[3].elements[1].AsInt(), -20);
  EXPECT_EQ(args[0].elements[3].elements[2].AsInt(), -3);
  ASSERT_EQ(args[0].elements[4].elements.size(), 2U);
  EXPECT_EQ(args[0].elements[4].elements[0].AsInt(), 'f');
  EXPECT_EQ(args[0].elements[4].elements[1].AsReal(), -4.2);
  EXPECT_EQ(args[0].elements[5].AsLongint(), -0x4'0000'0000LL);
}

TEST(DpiUnpackedAggregates, AnArrayOfStructuresStridesByTheSizeOfOne) {
  std::vector<DpiArgValue> args = {WholeValue(
      DataTypeKind::kStruct, {ReadingValue('a', 1.1), ReadingValue('b', 2.2)})};
  CallInC({SizedFormal(ReadingFormal(), {{0, 1}})}, args,
          [](void (*)(), void** objects, void*) {
            auto* readings = static_cast<Reading*>(objects[0]);
            EXPECT_EQ(readings[0].flag, 'a');
            EXPECT_EQ(readings[0].level, 1.1);
            EXPECT_EQ(readings[1].flag, 'b');
            EXPECT_EQ(readings[1].level, 2.2);
            readings[1] = {'c', 3.3};
          });
  ASSERT_EQ(args[0].elements.size(), 2U);
  EXPECT_EQ(args[0].elements[0].elements[1].AsReal(), 1.1);
  EXPECT_EQ(args[0].elements[1].elements[0].AsInt(), 'c');
  EXPECT_EQ(args[0].elements[1].elements[1].AsReal(), 3.3);
}

TEST(DpiUnpackedAggregates, AnArrayOfTwoDimensionsIsACArrayOfRows) {
  std::vector<DpiArgValue> elements;
  elements.reserve(6);
  for (int value = 10; value < 16; ++value) {
    elements.push_back(DpiArgValue::FromInt(value));
  }
  std::vector<DpiArgValue> args = {WholeValue(DataTypeKind::kInt, elements)};
  CallInC({SizedFormal(CFormal("grid", DataTypeKind::kInt, Direction::kInout),
                       {{0, 1}, {4, 6}})},
          args, [](void (*)(), void** objects, void*) {
            auto* rows = static_cast<int (*)[3]>(objects[0]);
            EXPECT_EQ(rows[0][2], 12);
            EXPECT_EQ(rows[1][0], 13);
            EXPECT_EQ(rows[1][2], 15);
            rows[1][1] = -14;
          });
  ASSERT_EQ(args[0].elements.size(), 6U);
  EXPECT_EQ(args[0].elements[3].AsInt(), 13);
  EXPECT_EQ(args[0].elements[4].AsInt(), -14);
}

}  // namespace
