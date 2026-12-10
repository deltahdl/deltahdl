#include <gtest/gtest.h>

#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/svdpi.h"

namespace {

void SeeSixteenInts(svOpenArrayHandle h) {
  unsigned long long sum = 0U;
  for (int n = 0; n < 16; ++n) {
    const auto* element = static_cast<const int*>(svGetArrElemPtr(
        h, 1 - (n / 8), 3 + ((n / 4) % 2), -1 - ((n / 2) % 2), 7 + (n % 2)));
    if (element == nullptr) return;
    sum += static_cast<unsigned long long>(*element)
           << static_cast<unsigned>(n);
  }
  SeeInC({svDimensions(h), static_cast<long long>(sum)});
}

TEST(ElementCanonicalAccess, ADesignsFourDimensionsAreReachedByPointer) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void see(input int a [][][][]);\n"
      "  int q [1:0][3:4][-1:-2][7:8];\n"
      "  initial begin\n"
      "    foreach (q[i, j, k, l])\n"
      "      q[i][j][k][l] = (1 - i) * 8 + (j - 3) * 4 + (-1 - k) * 2 + l - "
      "7;\n"
      "    see(q);\n"
      "  end\n",
      f, {{"see", CAddress(&SeeSixteenInts)}}, "annex_h_12_05_four");
  unsigned long long sum = 0U;
  for (unsigned n = 0U; n < 16U; ++n)
    sum += static_cast<unsigned long long>(n) << n;
  EXPECT_EQ(SeenInC(),
            (std::vector<long long>{5, static_cast<long long>(sum)}));
}

void MoveBitVectors(svOpenArrayHandle a, svOpenArrayHandle v) {
  SeeInC({svSize(a, 0)});
  for (int i = svLow(a, 1); i <= svHigh(a, 1); ++i) {
    svBitVecVal element[2] = {0, 0};
    svGetBitArrElem1VecVal(element, a, i);
    SeeInC({element[0]});
    SeeInC({element[1] & 0xFFU});
    svGetBitArrElemVecVal(element, a, i);
    SeeInC({element[0]});
  }
  for (int i = svLow(v, 1); i <= svHigh(v, 1); ++i) {
    svBitVecVal value = 0xA0U + static_cast<svBitVecVal>(i);
    svPutBitArrElem1VecVal(v, &value, i);
  }
}

TEST(ElementCanonicalAccess, ADesignsBitVectorsAreReadAndWritten) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void move(input bit [39:0] a [],\n"
      "                                    output bit [7:0] v []);\n"
      "  bit [39:0] a [4:3];\n"
      "  bit [7:0] v [2:5];\n"
      "  initial begin\n"
      "    a[3] = 40'h11_0000_0033; a[4] = 40'h22_0000_0044;\n"
      "    move(a, v);\n"
      "  end\n",
      f, {{"move", CAddress(&MoveBitVectors)}}, "annex_h_12_05_bits");
  EXPECT_EQ(SeenInC(),
            (std::vector<long long>{40, 0x33, 0x11, 0x33, 0x44, 0x22, 0x44}));
  EXPECT_EQ(DesignValue(f, "v[2]"), 0xA2U);
  EXPECT_EQ(DesignValue(f, "v[5]"), 0xA5U);
}

void AddInTwoAndThreeDimensions(svOpenArrayHandle a, svOpenArrayHandle b) {
  svBitVecVal two = 0;
  svGetBitArrElem2VecVal(&two, a, 3, -1);
  two += 1;
  svPutBitArrElem2VecVal(a, &two, 3, -1);
  svBitVecVal three = 0;
  svGetBitArrElem3VecVal(&three, b, 1, 6, 0);
  three += 1;
  svPutBitArrElem3VecVal(b, &three, 1, 6, 0);
  svBitVecVal last = 0x3F;
  svPutBitArrElemVecVal(b, &last, 2, 5, 1);
  SeeInC({two, three});
}

TEST(ElementCanonicalAccess, ADesignsInoutVectorsTakeTwoAndThreeIndices) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void add(inout bit [8:0] a [][],\n"
      "                                   inout bit [5:0] b [][][]);\n"
      "  bit [8:0] a [4:3][-1:0];\n"
      "  bit [5:0] b [1:2][6:5][0:1];\n"
      "  int seen, kept, third, last;\n"
      "  initial begin\n"
      "    foreach (a[i, j]) a[i][j] = i * 8 - j;\n"
      "    foreach (b[i, j, k]) b[i][j][k] = i * 16 + j + k * 8;\n"
      "    add(a, b);\n"
      "    seen = a[3][-1]; kept = a[4][0];\n"
      "    third = b[1][6][0]; last = b[2][5][1];\n"
      "  end\n",
      f, {{"add", CAddress(&AddInTwoAndThreeDimensions)}},
      "annex_h_12_05_dimensions");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{26, 23}));
  EXPECT_EQ(DesignValue(f, "seen"), 26U);
  EXPECT_EQ(DesignValue(f, "kept"), 32U);
  EXPECT_EQ(DesignValue(f, "third"), 23U);
  EXPECT_EQ(DesignValue(f, "last"), 63U);
}

}  // namespace
