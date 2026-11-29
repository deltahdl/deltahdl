#include <gtest/gtest.h>

#include <cstdint>
#include <utility>
#include <vector>

#include "parser/ast_type.h"
#include "simulator/dpi_c_type.h"

using namespace delta;

namespace {

DpiAggregateElement Basic(DataTypeKind kind, uint32_t width = 0) {
  DpiAggregateElement element;
  element.kind = kind;
  element.width = width;
  return element;
}

DpiAggregateElement Struct(std::vector<DpiAggregateElement> members) {
  DpiAggregateElement element;
  element.kind = DataTypeKind::kStruct;
  element.members = std::move(members);
  return element;
}

TEST(DpiUnpackedAggregates, AnAggregateOfLegalElementsIsAnArgument) {
  EXPECT_TRUE(DpiAggregateIsAnArgument(
      Struct({Basic(DataTypeKind::kInt), Basic(DataTypeKind::kReal)})));
  EXPECT_TRUE(DpiAggregateIsAnArgument(
      Struct({Basic(DataTypeKind::kBit, 8), Basic(DataTypeKind::kLogic, 32)})));
  EXPECT_TRUE(DpiAggregateIsAnArgument(Struct(
      {Basic(DataTypeKind::kInt), Struct({Basic(DataTypeKind::kChandle)})})));
  EXPECT_TRUE(DpiAggregateIsAnArgument(
      Struct({Basic(DataTypeKind::kByte), Basic(DataTypeKind::kBit, 16)})));
  EXPECT_FALSE(DpiAggregateIsAnArgument(
      Struct({Basic(DataTypeKind::kInt), Basic(DataTypeKind::kEvent)})));
  EXPECT_FALSE(DpiAggregateIsAnArgument(
      Struct({Struct({Basic(DataTypeKind::kEvent)})})));
}

TEST(DpiUnpackedAggregates, PurelyUnpackedElementsHaveTheCCompilersLayout) {
  EXPECT_TRUE(DpiAggregateLayoutIsCCompatible(
      Struct({Basic(DataTypeKind::kInt), Basic(DataTypeKind::kReal),
              Basic(DataTypeKind::kBit, 1), Basic(DataTypeKind::kChandle)})));
  EXPECT_TRUE(DpiAggregateLayoutIsCCompatible(Struct(
      {Basic(DataTypeKind::kInt), Struct({Basic(DataTypeKind::kLongint)})})));
  EXPECT_FALSE(DpiAggregateLayoutIsCCompatible(
      Struct({Basic(DataTypeKind::kInt), Basic(DataTypeKind::kBit, 8)})));
  EXPECT_FALSE(DpiAggregateLayoutIsCCompatible(Struct(
      {Basic(DataTypeKind::kInt), Struct({Basic(DataTypeKind::kInteger)})})));
}

}  // namespace
