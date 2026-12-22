#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_c_object.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_call.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

struct Reading {
  char flag;
  double level;
};

svOpenArrayHandle HandleIn(void** objects) {
  return *static_cast<svOpenArrayHandle*>(objects[0]);
}

DpiArg OpenOf(DataTypeKind type, uint32_t width = 0) {
  return OpenFormal(CFormal("a", type, Direction::kInout, width));
}

std::vector<long long> QueriesOfOneElement(const DpiArg& formal,
                                           DpiCTrampoline queries) {
  SeenInC().clear();
  std::vector<DpiArgValue> args = {
      WholeValue(formal.type, {DpiArgValue{}}, {{0, 0}})};
  CallInC({formal}, args, queries);
  return SeenInC();
}

TEST(DpiOpenArrayRanges, ThePackedPartIsNormalizedForEachElementType) {
  struct PackedPart {
    DpiArg formal;
    int left;
  };
  const std::vector<PackedPart> kParts = {
      {OpenOf(DataTypeKind::kBit, 8), 7},
      {OpenFormal(PackedFormal(DataTypeKind::kLogic, 40)), 39},
      {OpenOf(DataTypeKind::kReg, 12), 11},
      {OpenOf(DataTypeKind::kByte), 7},
      {OpenOf(DataTypeKind::kShortint), 15},
      {OpenOf(DataTypeKind::kInt), 31},
      {OpenOf(DataTypeKind::kInteger), 31},
      {OpenOf(DataTypeKind::kLongint), 63},
      {OpenOf(DataTypeKind::kTime), 63}};
  for (const PackedPart& part : kParts) {
    EXPECT_EQ(
        QueriesOfOneElement(part.formal,
                            [](void (*)(), void** objects, void*) {
                              svOpenArrayHandle handle = HandleIn(objects);
                              SeeInC({svLeft(handle, 0), svRight(handle, 0),
                                      svDimensions(handle)});
                            }),
        (std::vector<long long>{part.left, 0, 2}))
        << static_cast<int>(part.formal.type);
  }
}

TEST(DpiOpenArrayRanges, AnElementWithNoPackedPartAddsNoDimension) {
  for (const DataTypeKind kType :
       {DataTypeKind::kReal, DataTypeKind::kChandle, DataTypeKind::kString}) {
    EXPECT_EQ(QueriesOfOneElement(OpenOf(kType),
                                  [](void (*)(), void** objects, void*) {
                                    SeeInC({svDimensions(HandleIn(objects))});
                                  }),
              (std::vector<long long>{1}))
        << static_cast<int>(kType);
  }
}

TEST(DpiOpenArrayRanges, ElementsAreReachedByTheActualsOwnIndices) {
  SeenInC().clear();
  std::vector<DpiArgValue> args = {
      WholeValue(DataTypeKind::kInt,
                 {DpiArgValue::FromInt(1), DpiArgValue::FromInt(2),
                  DpiArgValue::FromInt(3)},
                 {{5, 3}})};
  CallInC({OpenOf(DataTypeKind::kInt)}, args,
          [](void (*)(), void** objects, void*) {
            svOpenArrayHandle handle = HandleIn(objects);
            SeeInC({svLeft(handle, 1), svRight(handle, 1)});
            for (int i = svLow(handle, 1); i <= svHigh(handle, 1); ++i) {
              auto* element = static_cast<int*>(svGetArrElemPtr1(handle, i));
              SeeInC({*element});
              *element = (*element * 10) + i;
            }
          });
  EXPECT_EQ(SeenInC(), (std::vector<long long>{5, 3, 3, 2, 1}));
  ASSERT_EQ(args[0].elements.size(), 3U);
  EXPECT_EQ(args[0].elements[0].AsInt(), 15);
  EXPECT_EQ(args[0].elements[1].AsInt(), 24);
  EXPECT_EQ(args[0].elements[2].AsInt(), 33);
  ASSERT_EQ(args[0].ranges.size(), 1U);
  EXPECT_EQ(args[0].ranges[0].left, 5);
  EXPECT_EQ(args[0].ranges[0].right, 3);
}

TEST(DpiOpenArrayRanges, TwoUnsizedDimensionsKeepTheirRanges) {
  std::vector<DpiArgValue> elements;
  elements.reserve(6);
  for (int value = 0; value < 6; ++value) {
    elements.push_back(DpiArgValue::FromInt(value));
  }
  std::vector<DpiArgValue> args = {
      WholeValue(DataTypeKind::kInt, elements, {{11, 12}, {8, 6}})};
  CallInC({OpenOf(DataTypeKind::kInt)}, args,
          [](void (*)(), void** objects, void*) {
            svOpenArrayHandle handle = HandleIn(objects);
            EXPECT_EQ(svLeft(handle, 1), 11);
            EXPECT_EQ(svRight(handle, 1), 12);
            EXPECT_EQ(svLeft(handle, 2), 8);
            EXPECT_EQ(svRight(handle, 2), 6);
            auto* element = static_cast<int*>(svGetArrElemPtr2(handle, 12, 8));
            EXPECT_EQ(*element, 3);
            *element = 30;
          });
  ASSERT_EQ(args[0].elements.size(), 6U);
  EXPECT_EQ(args[0].elements[3].AsInt(), 30);
  EXPECT_EQ(args[0].elements[5].AsInt(), 5);
}

TEST(DpiOpenArrayRanges, ScalarElementsAreCanonicalAndHaveNoAddress) {
  std::vector<DpiArgValue> args = {WholeValue(
      DataTypeKind::kLogic,
      {DpiArgValue::FromLogic(sv_z), DpiArgValue::FromLogic(sv_1)}, {{0, 1}})};
  CallInC({OpenOf(DataTypeKind::kLogic)}, args,
          [](void (*)(), void** objects, void*) {
            svOpenArrayHandle handle = HandleIn(objects);
            EXPECT_EQ(svGetArrElemPtr1(handle, 0), nullptr);
            EXPECT_EQ(svGetLogicArrElem1(handle, 0), sv_z);
            EXPECT_EQ(svGetLogicArrElem1(handle, 1), sv_1);
            svPutLogicArrElem1(handle, sv_x, 1);
          });
  ASSERT_EQ(args[0].elements.size(), 2U);
  ExpectCanonicalWords(args[0].elements[0], {{0, 1}});
  ExpectCanonicalWords(args[0].elements[1], {{1, 1}});
}

TEST(DpiOpenArrayRanges, PackedElementsHaveTheAddressOfTheirCanonicalForm) {
  for (const DpiArg& formal :
       {OpenOf(DataTypeKind::kBit, 40),
        OpenFormal(PackedFormal(DataTypeKind::kBit, 40))}) {
    std::vector<DpiArgValue> args = {
        WholeValue(DataTypeKind::kBit,
                   {DpiArgValue::FromLogicVecWords({{0x1U, 0}, {0x2U, 0}}, 40,
                                                   DataTypeKind::kBit),
                    DpiArgValue::FromLogicVecWords({{0x3U, 0}, {0x4U, 0}}, 40,
                                                   DataTypeKind::kBit)},
                   {{0, 1}})};
    CallInC({formal}, args, [](void (*)(), void** objects, void*) {
      auto* words =
          static_cast<svBitVecVal*>(svGetArrElemPtr1(HandleIn(objects), 1));
      EXPECT_EQ(words[0], 0x3U);
      EXPECT_EQ(words[1], 0x4U);
      words[1] = 0x55U;
    });
    ASSERT_EQ(args[0].elements.size(), 2U);
    ExpectCanonicalWords(args[0].elements[0], {{0x1U, 0}, {0x2U, 0}});
    ExpectCanonicalWords(args[0].elements[1], {{0x3U, 0}, {0x55U, 0}});
  }
}

TEST(DpiOpenArrayRanges, StructureElementsAreCStructures) {
  const auto kReading = [](int flag, double level) {
    return WholeValue(DataTypeKind::kStruct, {DpiArgValue::FromInt(flag),
                                              DpiArgValue::FromReal(level)});
  };
  std::vector<DpiArgValue> args = {
      WholeValue(DataTypeKind::kStruct,
                 {kReading('a', 0.1), kReading('b', 0.2)}, {{2, 3}})};
  CallInC(
      {OpenFormal(StructFormal(
          "r", {CFormal("flag", DataTypeKind::kByte, Direction::kInout),
                CFormal("level", DataTypeKind::kReal, Direction::kInout)}))},
      args, [](void (*)(), void** objects, void*) {
        auto* reading =
            static_cast<Reading*>(svGetArrElemPtr1(HandleIn(objects), 3));
        EXPECT_EQ(reading->flag, 'b');
        EXPECT_EQ(reading->level, 0.2);
        reading->level = 0.4;
      });
  ASSERT_EQ(args[0].elements.size(), 2U);
  EXPECT_EQ(args[0].elements[0].elements[1].AsReal(), 0.1);
  EXPECT_EQ(args[0].elements[1].elements[1].AsReal(), 0.4);
}

TEST(DpiOpenArrayRanges, AnEmptyDynamicArrayHasNoElements) {
  std::vector<DpiArgValue> args = {WholeValue(DataTypeKind::kInt, {})};
  CallInC({OpenOf(DataTypeKind::kInt)}, args,
          [](void (*)(), void** objects, void*) {
            svOpenArrayHandle handle = HandleIn(objects);
            EXPECT_EQ(svSize(handle, 1), 0);
            EXPECT_EQ(svGetArrElemPtr1(handle, 0), nullptr);
          });
  EXPECT_TRUE(args[0].elements.empty());
}

}  // namespace
