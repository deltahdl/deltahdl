#include <gtest/gtest.h>

#include "simulator/svdpi.h"
#include "simulator/svdpi_open_array.h"

namespace {

TEST(DpiArrayAccess, AnOpenArrayKeepsTheActualsOwnRanges) {
  const SvOpenArrayDimRange kRanges[] = {{31, 0}, {3, 1}, {2, 5}};
  SvOpenArrayDesc desc;
  desc.data = nullptr;
  desc.n_dims = 3;
  desc.has_packed_part = 1;
  desc.ranges = kRanges;
  desc.elem_size = 0;
  svOpenArrayHandle h = &desc;
  EXPECT_EQ(svLeft(h, 1), 3);
  EXPECT_EQ(svRight(h, 1), 1);
  EXPECT_EQ(svLow(h, 1), 1);
  EXPECT_EQ(svHigh(h, 1), 3);
  EXPECT_EQ(svLeft(h, 2), 2);
  EXPECT_EQ(svRight(h, 2), 5);
  EXPECT_EQ(svLow(h, 2), 2);
  EXPECT_EQ(svHigh(h, 2), 5);
}

}  // namespace
