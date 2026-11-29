#include <gtest/gtest.h>

#include <type_traits>

#include "simulator/svdpi.h"
#include "simulator/svdpi_open_array.h"

namespace {

svOpenArrayHandle MakeHandle(const SvOpenArrayDimRange* ranges, int n_dims,
                             SvOpenArrayDesc* desc) {
  desc->data = nullptr;
  desc->n_dims = n_dims;
  desc->has_packed_part = 1;
  desc->ranges = ranges;
  return desc;
}

TEST(ArrayQueryingFunctions, DimensionZeroIsPackedPart) {
  const SvOpenArrayDimRange kRanges[] = {{15, 0}, {0, 7}, {-1, -8}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 3, &desc);

  EXPECT_EQ(svLeft(h, 0), 15);
  EXPECT_EQ(svRight(h, 0), 0);

  EXPECT_EQ(svLeft(h, 1), 0);
  EXPECT_EQ(svRight(h, 1), 7);
  EXPECT_EQ(svLeft(h, 2), -1);
  EXPECT_EQ(svRight(h, 2), -8);
}

TEST(ArrayQueryingFunctions, LowHighSizeAnswerForAnAscendingRange) {
  const SvOpenArrayDimRange kRanges[] = {{15, 0}, {0, 7}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 2, &desc);

  EXPECT_EQ(svLow(h, 1), 0);
  EXPECT_EQ(svHigh(h, 1), 7);
  EXPECT_EQ(svSize(h, 1), 8);
}

TEST(ArrayQueryingFunctions, LowHighSizeAnswerForADescendingRange) {
  const SvOpenArrayDimRange kRanges[] = {{15, 0}, {-1, -8}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 2, &desc);

  EXPECT_EQ(svLow(h, 0), 0);
  EXPECT_EQ(svHigh(h, 0), 15);
  EXPECT_EQ(svSize(h, 0), 16);

  EXPECT_EQ(svLow(h, 1), -8);
  EXPECT_EQ(svHigh(h, 1), -1);
  EXPECT_EQ(svSize(h, 1), 8);
}

TEST(ArrayQueryingFunctions, IncrementAnswersForBothDirections) {
  const SvOpenArrayDimRange kRanges[] = {{15, 0}, {0, 7}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 2, &desc);

  EXPECT_EQ(svIncrement(h, 0), 1);
  EXPECT_EQ(svIncrement(h, 1), -1);
}

TEST(ArrayQueryingFunctions, DimensionsCountsPackedPlusUnpacked) {
  const SvOpenArrayDimRange kRanges[] = {{15, 0}, {0, 7}, {-1, -8}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 3, &desc);

  EXPECT_EQ(svDimensions(h), 3);
}

TEST(ArrayQueryingFunctions, DegenerateSingleElementRange) {
  const SvOpenArrayDimRange kRanges[] = {{0, 0}, {0, 0}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 2, &desc);

  EXPECT_EQ(svLow(h, 0), 0);
  EXPECT_EQ(svHigh(h, 0), 0);
  EXPECT_EQ(svSize(h, 0), 1);
  EXPECT_EQ(svIncrement(h, 0), 1);
}

TEST(ArrayQueryingFunctions, OutOfRangeDimensionAndNullHandle) {
  const SvOpenArrayDimRange kRanges[] = {{15, 0}, {0, 7}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 2, &desc);

  EXPECT_EQ(svLeft(h, 2), 0);
  EXPECT_EQ(svRight(h, 5), 0);
  EXPECT_EQ(svLow(h, -1), 0);
  EXPECT_EQ(svHigh(h, 2), 0);
  EXPECT_EQ(svSize(h, 2), 0);
  EXPECT_EQ(svIncrement(h, 2), 0);

  EXPECT_EQ(svDimensions(nullptr), 0);
  EXPECT_EQ(svLeft(nullptr, 0), 0);
  EXPECT_EQ(svSize(nullptr, 0), 0);
  EXPECT_EQ(svIncrement(nullptr, 0), 0);
  EXPECT_EQ(svGetArrElemPtr(nullptr, 0), nullptr);
}

TEST(ArrayQueryingFunctions, TheQueriesHaveTheirPrototypes) {
  EXPECT_TRUE((std::is_same_v<decltype(svLeft), int(svOpenArrayHandle, int)>));
  EXPECT_TRUE((std::is_same_v<decltype(svRight), decltype(svLeft)>));
  EXPECT_TRUE((std::is_same_v<decltype(svLow), decltype(svLeft)>));
  EXPECT_TRUE((std::is_same_v<decltype(svHigh), decltype(svLeft)>));
  EXPECT_TRUE((std::is_same_v<decltype(svIncrement), decltype(svLeft)>));
  EXPECT_TRUE((std::is_same_v<decltype(svSize), decltype(svLeft)>));
  EXPECT_TRUE((std::is_same_v<decltype(svDimensions), int(svOpenArrayHandle)>));
}

}  // namespace
