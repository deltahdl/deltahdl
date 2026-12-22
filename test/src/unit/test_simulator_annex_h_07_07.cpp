#include <gtest/gtest.h>

#include <type_traits>
#include <vector>

#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_c_object.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_type.h"
#include "simulator/svdpi.h"

namespace {

TEST(PackedArrayCanonicalRepresentation, ElementCarrierWidths) {
  EXPECT_EQ(sizeof(svBitVecVal), 4u);
  EXPECT_EQ(sizeof(svLogicVecVal), 8u);
  EXPECT_EQ(sizeof(delta::SvBitVecVal), sizeof(svBitVecVal));
  EXPECT_EQ(sizeof(delta::SvLogicVecVal), sizeof(svLogicVecVal));
}

TEST(PackedArrayCanonicalRepresentation, LogicVecValIsVpiVecval) {
  static_assert(std::is_same<svLogicVecVal, s_vpi_vecval>::value,
                "svLogicVecVal must be the s_vpi_vecval type");

  s_vpi_vecval raw;
  raw.aval = 0x5u;
  raw.bval = 0x2u;

  const svLogicVecVal* as_logic = &raw;
  EXPECT_EQ(svGetBitselLogic(as_logic, 0), sv_1);
  EXPECT_EQ(svGetBitselLogic(as_logic, 1), sv_z);
  EXPECT_EQ(svGetBitselLogic(as_logic, 2), sv_1);
}

TEST(PackedArrayCanonicalRepresentation, GroupedInto32BitElements) {
  EXPECT_EQ(SV_PACKED_DATA_NELEMS(1), 1);
  EXPECT_EQ(SV_PACKED_DATA_NELEMS(32), 1);
  EXPECT_EQ(SV_PACKED_DATA_NELEMS(33), 2);
  EXPECT_EQ(SV_PACKED_DATA_NELEMS(64), 2);
  EXPECT_EQ(SV_PACKED_DATA_NELEMS(65), 3);

  svBitVecVal vec[2] = {0u, 0u};
  svPutBitselBit(vec, 40, 1);
  EXPECT_EQ(vec[0], 0u);
  EXPECT_EQ(vec[1], 1u << 8U);
  EXPECT_EQ(svGetBitselBit(vec, 40), 1u);
}

TEST(PackedArrayCanonicalRepresentation,
     FirstElementHoldsLeastSignificantBits) {
  svBitVecVal vec[2] = {0u, 0u};
  svPutBitselBit(vec, 0, 1);
  svPutBitselBit(vec, 32, 1);
  EXPECT_EQ(vec[0], 1u);
  EXPECT_EQ(vec[1], 1u);

  svLogicVecVal lvec[2] = {{0u, 0u}, {0u, 0u}};
  svPutBitselLogic(lvec, 0, sv_1);
  svPutBitselLogic(lvec, 33, sv_z);
  EXPECT_EQ(lvec[0].aval, 1u);
  EXPECT_EQ(lvec[0].bval, 0u);
  EXPECT_EQ(lvec[1].aval, 0u);
  EXPECT_EQ(lvec[1].bval, 1u << 1U);
}

TEST(PackedArrayCanonicalRepresentation, UnusedBitsAreMaskedByConsumer) {
  svBitVecVal elem = 0xFFFFFFE9u;
  EXPECT_EQ(SV_MASK(5), 0x1Fu);
  EXPECT_EQ(SV_GET_UNSIGNED_BITS(elem, 5), 0x09u);

  svBitVecVal high_bit_set = 0x1Fu;
  svBitVecVal high_bit_clear = 0x0Fu;
  int narrow_width = 4;
  EXPECT_EQ(SV_GET_SIGNED_BITS(high_bit_set, narrow_width), 0xFFFFFFFFu);
  EXPECT_EQ(SV_GET_SIGNED_BITS(high_bit_clear, narrow_width), 0x0Fu);
}

TEST(PackedArrayCanonicalRepresentation, PartSelectStraddlesElementBoundary) {
  svBitVecVal vec[2] = {0xF0000000u, 0x0000000Au};
  svBitVecVal out = 0u;
  svGetPartselBit(&out, vec, 28, 8);
  EXPECT_EQ(out, 0xAFu);
}

TEST(PackedArrayCanonicalRepresentation, FullWidthElementHasNoUnusedBits) {
  svBitVecVal full_elem = 0xDEADBEEFu;
  int full_width = 32;
  EXPECT_EQ(SV_GET_UNSIGNED_BITS(full_elem, full_width), 0xDEADBEEFu);
  EXPECT_EQ(SV_GET_SIGNED_BITS(full_elem, full_width), 0xDEADBEEFu);
}

TEST(DpiCanonicalRepresentation, TwoStateInBitVecValFourStateInLogicVecVal) {
  using delta::DataTypeKind;
  EXPECT_EQ(delta::DpiCanonicalElementType(DataTypeKind::kBit), "svBitVecVal");
  EXPECT_EQ(delta::DpiCanonicalElementType(DataTypeKind::kLogic),
            "svLogicVecVal");
  EXPECT_EQ(delta::DpiCanonicalElementType(DataTypeKind::kReg),
            "svLogicVecVal");
  EXPECT_EQ(delta::DpiCanonicalElementType(DataTypeKind::kInteger),
            "svLogicVecVal");
  EXPECT_EQ(delta::DpiCanonicalElementType(DataTypeKind::kTime),
            "svLogicVecVal");
  EXPECT_EQ(delta::DpiCanonicalElementType(DataTypeKind::kReal), "");
  EXPECT_EQ(delta::DpiCanonicalElementType(DataTypeKind::kString), "");
  EXPECT_EQ(delta::DpiCanonicalElementType(DataTypeKind::kStruct), "");
}

TEST(DpiCanonicalRepresentation, ATwoStateArrayCrossesLeastSignificantFirst) {
  std::vector<delta::DpiArgValue> args = {delta::DpiArgValue::FromLogicVecWords(
      {{0x89ABCDEFU, 0}, {0x12U, 0}}, 40, delta::DataTypeKind::kBit)};
  CallInC({PackedFormal(delta::DataTypeKind::kBit, 40)}, args,
          [](void (*)(), void** objects, void*) {
            auto* words = static_cast<svBitVecVal*>(objects[0]);
            EXPECT_EQ(words[0], 0x89ABCDEFU);
            EXPECT_EQ(words[1], 0x12U);
            words[0] = 0x76543210U;
            words[1] = 0xFFFFFF5AU;
          });
  ExpectCanonicalWords(args[0], {{0x76543210U, 0}, {0x5AU, 0}});
  EXPECT_EQ(args[0].VecWidth(), 40U);
}

TEST(DpiCanonicalRepresentation, AFourStateArrayCrossesAsPairsOfWords) {
  std::vector<delta::DpiArgValue> args = {delta::DpiArgValue::FromLogicVecWords(
      {{0xF0F0F0F0U, 0x0000FFFFU}, {0x3U, 0x1U}}, 40,
      delta::DataTypeKind::kLogic)};
  CallInC({PackedFormal(delta::DataTypeKind::kLogic, 40)}, args,
          [](void (*)(), void** objects, void*) {
            auto* words = static_cast<svLogicVecVal*>(objects[0]);
            EXPECT_EQ(words[0].aval, 0xF0F0F0F0U);
            EXPECT_EQ(words[0].bval, 0x0000FFFFU);
            EXPECT_EQ(words[1].aval, 0x3U);
            EXPECT_EQ(words[1].bval, 0x1U);
            words[0] = {0x1U, 0x2U};
            words[1] = {0xFFFFFF04U, 0xFFFFFF80U};
          });
  ExpectCanonicalWords(args[0], {{0x1U, 0x2U}, {0x04U, 0x80U}});
}

TEST(DpiCanonicalRepresentation, IntegerAndTimeCrossAsFourStateArrays) {
  std::vector<delta::DpiArgValue> args = {
      delta::DpiArgValue::FromLogicVec({0x0000F0F0U, 0x00FF00FFU}),
      delta::DpiArgValue::FromLogicVecWords({{0x11U, 0}, {0x22U, 0x20U}}, 64,
                                            delta::DataTypeKind::kTime)};
  CallInC(
      {CFormal("i", delta::DataTypeKind::kInteger, delta::Direction::kInout),
       CFormal("t", delta::DataTypeKind::kTime, delta::Direction::kInout)},
      args, [](void (*)(), void** objects, void*) {
        auto* integer = static_cast<svLogicVecVal*>(objects[0]);
        EXPECT_EQ(integer->aval, 0x0000F0F0U);
        EXPECT_EQ(integer->bval, 0x00FF00FFU);
        *integer = {0x5U, 0x6U};
        auto* time = static_cast<svLogicVecVal*>(objects[1]);
        EXPECT_EQ(time[0].aval, 0x11U);
        EXPECT_EQ(time[1].aval, 0x22U);
        EXPECT_EQ(time[1].bval, 0x20U);
        time[1] = {0x80000000U, 0x40000000U};
      });
  EXPECT_EQ(args[0].AsLogicVec().aval, 0x5U);
  EXPECT_EQ(args[0].AsLogicVec().bval, 0x6U);
  ExpectCanonicalWords(args[1], {{0x11U, 0}, {0x80000000U, 0x40000000U}});
}

TEST(DpiCanonicalRepresentation, AnArrayOfOneBitIsOneCanonicalElement) {
  delta::DpiArgValue reg = delta::DpiArgValue::FromLogic(sv_x);
  reg.type = delta::DataTypeKind::kReg;
  std::vector<delta::DpiArgValue> args = {delta::DpiArgValue::FromBit(sv_1),
                                          delta::DpiArgValue::FromLogic(sv_z),
                                          reg};
  CallInC({PackedFormal(delta::DataTypeKind::kBit, 1),
           PackedFormal(delta::DataTypeKind::kLogic, 1),
           PackedFormal(delta::DataTypeKind::kReg, 1)},
          args, [](void (*)(), void** objects, void*) {
            auto* bit = static_cast<svBitVecVal*>(objects[0]);
            EXPECT_EQ(*bit & 1U, 1U);
            *bit = 0xFFFFFFFEU;
            auto* logic = static_cast<svLogicVecVal*>(objects[1]);
            EXPECT_EQ(logic->aval & 1U, 0U);
            EXPECT_EQ(logic->bval & 1U, 1U);
            *logic = {0xFFFFFFFFU, 0xFFFFFFFEU};
            const auto* held = static_cast<const svLogicVecVal*>(objects[2]);
            EXPECT_EQ(held->aval & 1U, 1U);
            EXPECT_EQ(held->bval & 1U, 1U);
          });
  ExpectCanonicalWords(args[0], {{0, 0}});
  ExpectCanonicalWords(args[1], {{1, 0}});
  ExpectCanonicalWords(args[2], {{1, 1}});
}

}  // namespace
