#include <gtest/gtest.h>

#include <cstdlib>

#include "helpers_open_array_natural_order.h"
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

TEST(MappingSvRangesToCRanges, PackedRangeNormalizedLsbZeroMsbAbsLminusR) {
  struct Case {
    int l;
    int r;
  };
  const Case kCases[] = {{7, 4}, {4, 7}, {2, -3}};
  for (const Case& c : kCases) {
    const int kMsb = std::abs(c.l - c.r);
    const int kWidth = kMsb + 1;
    const int kWords = SV_PACKED_DATA_NELEMS(kWidth);
    ASSERT_LE(kWords, 2);
    svBitVecVal vec[2] = {0u, 0u};

    svPutBitselBit(vec, 0, 1);
    svPutBitselBit(vec, kMsb, 1);

    EXPECT_EQ(svGetBitselBit(vec, 0), 1u);
    EXPECT_EQ(svGetBitselBit(vec, kMsb), 1u);

    for (int i = 0; i < kWidth; ++i) {
      const svBit kExpected = (i == 0 || i == kMsb) ? 1u : 0u;
      EXPECT_EQ(svGetBitselBit(vec, i), kExpected)
          << "L=" << c.l << " R=" << c.r;
    }
  }
}

TEST(MappingSvRangesToCRanges, SingleElementPackedRangeNormalizesToZeroZero) {
  const int kL = 5, kR = 5;
  EXPECT_EQ(std::abs(kL - kR), 0);

  svBitVecVal vec = 0u;
  svPutBitselBit(&vec, 0, 1);
  EXPECT_EQ(svGetBitselBit(&vec, 0), 1u);
  EXPECT_EQ(vec, 1u);
}

TEST(MappingSvRangesToCRanges, UnpackedNaturalOrderMinToZeroMaxToAbs) {
  struct Case {
    int l;
    int r;
  };
  const Case kCases[] = {{0, 7}, {7, 0}, {-1, -8}};
  for (const Case& c : kCases) {
    const SvOpenArrayDimRange kRanges[] = {{0, 0}, {c.l, c.r}};
    SvOpenArrayDesc desc;
    svOpenArrayHandle h = MakeHandle(kRanges, 2, &desc);

    ExpectUnpackedNaturalOrderMinToZeroMaxToAbs(h, 1, c.l, c.r);
  }
}

TEST(MappingSvRangesToCRanges, UnpackedLowerIndicesGoFirst) {
  const SvOpenArrayDimRange kRanges[] = {{0, 0}, {3, -2}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 2, &desc);

  const int kLo = svLow(h, 1);
  const int kSize = svSize(h, 1);
  EXPECT_EQ(kLo, -2);
  EXPECT_EQ(kSize, 6);

  int expected_c = 0;
  for (int sv = kLo; sv < kLo + kSize; ++sv) {
    EXPECT_EQ(sv - kLo, expected_c);
    ++expected_c;
  }
  EXPECT_EQ(expected_c, kSize);
}

TEST(MappingSvRangesToCRanges, WorkedExampleNormalizedForm) {
  const int kPackedSizes[] = {std::abs(2 - 3) + 1, std::abs(1 - 3) + 1,
                              std::abs(2 - 0) + 1};
  int packed_width = 1;
  for (int s : kPackedSizes) packed_width *= s;
  EXPECT_EQ(packed_width, 18);

  const SvOpenArrayDimRange kRanges[] = {{17, 0}, {1, 10}, {31, 0}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 3, &desc);

  EXPECT_EQ(svSize(h, 0), 18);
  EXPECT_EQ(std::abs(svLeft(h, 0) - svRight(h, 0)), 17);
  svBitVecVal packed = 0u;
  svPutBitselBit(&packed, 17, 1);
  EXPECT_EQ(svGetBitselBit(&packed, 17), 1u);

  EXPECT_EQ(svLow(h, 1), 1);
  EXPECT_EQ(svSize(h, 1), 10);
  EXPECT_EQ(svLow(h, 1) - svLow(h, 1), 0);
  EXPECT_EQ(svHigh(h, 1) - svLow(h, 1), 9);

  EXPECT_EQ(svLow(h, 2), 0);
  EXPECT_EQ(svSize(h, 2), 32);
  EXPECT_EQ(svHigh(h, 2) - svLow(h, 2), 31);
}

TEST(MappingSvRangesToCRanges, MappingAppliesInBothCallDirections) {
  const int kL = 11, kR = 4;
  const int kMsb = std::abs(kL - kR);
  const int kWidth = kMsb + 1;
  svBitVecVal vec = 0u;

  for (int i = 0; i < kWidth; ++i) {
    if (i % 2 == 0) svPutBitselBit(&vec, i, 1);
  }

  for (int i = 0; i < kWidth; ++i) {
    EXPECT_EQ(svGetBitselBit(&vec, i),
              static_cast<svBit>(i % 2 == 0 ? 1u : 0u));
  }
  EXPECT_EQ(svGetBitselBit(&vec, 0), 1u);
  EXPECT_EQ(svGetBitselBit(&vec, kMsb), 0u);
}

TEST(MappingSvRangesToCRanges, PackedRangeWiderThanCanonicalWordNormalizes) {
  const int kL = 40, kR = 1;
  const int kMsb = std::abs(kL - kR);
  const int kWidth = kMsb + 1;
  ASSERT_EQ(SV_PACKED_DATA_NELEMS(kWidth), 2);
  svBitVecVal vec[2] = {0u, 0u};

  svPutBitselBit(vec, 0, 1);
  svPutBitselBit(vec, kMsb, 1);

  EXPECT_EQ(svGetBitselBit(vec, 0), 1u);
  EXPECT_EQ(svGetBitselBit(vec, kMsb), 1u);
  EXPECT_EQ(vec[0], 1u);
  EXPECT_EQ(vec[1], 1u << 7U);
}

TEST(MappingSvRangesToCRanges, SingleElementUnpackedDimensionMapsToZero) {
  const SvOpenArrayDimRange kRanges[] = {{0, 0}, {-4, -4}};
  SvOpenArrayDesc desc;
  svOpenArrayHandle h = MakeHandle(kRanges, 2, &desc);

  EXPECT_EQ(svLow(h, 1), -4);
  EXPECT_EQ(svHigh(h, 1), -4);
  EXPECT_EQ(svSize(h, 1), 1);
  EXPECT_EQ(svHigh(h, 1) - svLow(h, 1), 0);
}

}  // namespace
