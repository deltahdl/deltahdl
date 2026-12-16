#include <gtest/gtest.h>

#include "simulator/svdpi.h"
#include "simulator/svdpi_open_array.h"

namespace {

TEST(DpiMultidimensionalArrays, AnOpenArrayReportsEveryUnpackedDimension) {
  const SvOpenArrayDimRange kRanges[] = {
      {47, 0}, {1, 0}, {2, 0}, {3, 0}, {1, 4}};
  SvOpenArrayDesc desc;
  desc.data = nullptr;
  desc.n_dims = 5;
  desc.has_packed_part = 1;
  desc.ranges = kRanges;
  desc.elem_size = 0;
  svOpenArrayHandle h = &desc;
  EXPECT_EQ(svDimensions(h), 5);
  EXPECT_EQ(svSize(h, 0), 48);
  EXPECT_EQ(svSize(h, 4), 4);
}

}  // namespace
