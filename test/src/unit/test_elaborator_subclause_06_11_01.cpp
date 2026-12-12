#include <gtest/gtest.h>

#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "elaborator/net_data_type.h"
#include "elaborator/simple_bit_vector.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

bool IsSimpleBitVector(const DataType& type) {
  const TypedefMap kTypedefs;
  const std::unordered_map<std::string_view, std::vector<Expr*>> kDims;
  const std::unordered_set<std::string_view> kClasses;
  return IsSimpleBitVectorType(
      type,
      {.typedefs = kTypedefs, .typedef_dims = kDims, .class_names = kClasses});
}

bool IsSimpleBitVector(DataTypeKind kind) {
  DataType type;
  type.kind = kind;
  return IsSimpleBitVector(type);
}

TEST(IntegralType, IntegerTypesAreIntegral) {
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kBit));
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kLogic));
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kReg));
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kByte));
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kShortint));
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kInt));
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kLongint));
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kInteger));
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kTime));
}

TEST(IntegralType, EnumIsIntegral) {
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kEnum));
}

TEST(IntegralType, NonIntegralTypes) {
  EXPECT_FALSE(IsIntegralType(DataTypeKind::kReal));
  EXPECT_FALSE(IsIntegralType(DataTypeKind::kShortreal));
  EXPECT_FALSE(IsIntegralType(DataTypeKind::kRealtime));
  EXPECT_FALSE(IsIntegralType(DataTypeKind::kString));
  EXPECT_FALSE(IsIntegralType(DataTypeKind::kVoid));
  EXPECT_FALSE(IsIntegralType(DataTypeKind::kChandle));
  EXPECT_FALSE(IsIntegralType(DataTypeKind::kEvent));
}

TEST(IntegralType, ImplicitTypeIsIntegral) {
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kImplicit));
}

TEST(SimpleBitVectorType, BuiltInIntegerKindsAreSimpleBitVectorTypes) {
  EXPECT_TRUE(IsSimpleBitVector(DataTypeKind::kBit));
  EXPECT_TRUE(IsSimpleBitVector(DataTypeKind::kLogic));
  EXPECT_TRUE(IsSimpleBitVector(DataTypeKind::kReg));
  EXPECT_TRUE(IsSimpleBitVector(DataTypeKind::kByte));
  EXPECT_TRUE(IsSimpleBitVector(DataTypeKind::kShortint));
  EXPECT_TRUE(IsSimpleBitVector(DataTypeKind::kInt));
  EXPECT_TRUE(IsSimpleBitVector(DataTypeKind::kLongint));
  EXPECT_TRUE(IsSimpleBitVector(DataTypeKind::kInteger));
  EXPECT_TRUE(IsSimpleBitVector(DataTypeKind::kTime));
}

TEST(SimpleBitVectorType, NonIntegerKindsAreNotSimpleBitVectorTypes) {
  EXPECT_FALSE(IsSimpleBitVector(DataTypeKind::kReal));
  EXPECT_FALSE(IsSimpleBitVector(DataTypeKind::kShortreal));
  EXPECT_FALSE(IsSimpleBitVector(DataTypeKind::kString));
  EXPECT_FALSE(IsSimpleBitVector(DataTypeKind::kVoid));
  EXPECT_FALSE(IsSimpleBitVector(DataTypeKind::kEnum));
  EXPECT_FALSE(IsSimpleBitVector(DataTypeKind::kChandle));
}

TEST(SimpleBitVectorType, PackedStructIsNotSimpleBitVectorType) {
  DataType packed_struct;
  packed_struct.kind = DataTypeKind::kStruct;
  packed_struct.is_packed = true;
  EXPECT_FALSE(IsSimpleBitVector(packed_struct));
}

TEST(SimpleBitVectorType, PackedUnionIsNotSimpleBitVectorType) {
  DataType packed_union;
  packed_union.kind = DataTypeKind::kUnion;
  packed_union.is_packed = true;
  EXPECT_FALSE(IsSimpleBitVector(packed_union));
}

TEST(SimpleBitVectorType, MultidimensionalPackedArrayIsNotSimpleBitVectorType) {
  Expr bound;
  DataType multidim;
  multidim.kind = DataTypeKind::kLogic;
  multidim.packed_dim_left = &bound;
  multidim.packed_dim_right = &bound;
  multidim.extra_packed_dims.emplace_back(&bound, &bound);
  EXPECT_FALSE(IsSimpleBitVector(multidim));
}

TEST(SimpleBitVectorType, OneDimensionalPackedLogicIsSimpleBitVectorType) {
  Expr bound;
  DataType v;
  v.kind = DataTypeKind::kLogic;
  v.packed_dim_left = &bound;
  v.packed_dim_right = &bound;
  EXPECT_TRUE(IsSimpleBitVector(v));
}

}  // namespace
