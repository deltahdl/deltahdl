#include <gtest/gtest.h>

#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

void SeeWhatLiesOutside(svOpenArrayHandle h) {
  SeeInC({static_cast<long long>(svGetArrElemPtr2(h, 11, 1) != nullptr),
          static_cast<long long>(svGetArrElemPtr2(h, 99, 0) != nullptr),
          static_cast<long long>(svGetArrElemPtr2(h, 11, 99) != nullptr),
          static_cast<long long>(svGetArrElemPtr(h, 11, 99) != nullptr)});
}

TEST(ActualRepresentation, ADesignsElementOutsideItsRangesHasNoAddress) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void see(input int a [][]);\n"
      "  int m [11:12][0:1];\n"
      "  initial see(m);\n",
      f, {{"see", CAddress(&SeeWhatLiesOutside)}}, "annex_h_12_04_outside");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1, 0, 0, 0}));
}

void SeeTheWholeArrayOfInts(svOpenArrayHandle h) {
  const auto* whole = static_cast<const int*>(svGetArrayPtr(h));
  if (whole == nullptr) {
    SeeInC({0, svSizeOfArray(h)});
    return;
  }
  SeeInC({whole[0], whole[2], svSizeOfArray(h)});
}

TEST(ActualRepresentation, DISABLED_ADesignsArrayOfIntsHasAnAddress) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void see(input int a []);\n"
      "  int x [3:1];\n"
      "  initial begin\n"
      "    x[3] = 30; x[2] = 20; x[1] = 10;\n"
      "    see(x);\n"
      "  end\n",
      f, {{"see", CAddress(&SeeTheWholeArrayOfInts)}}, "annex_h_12_04_whole");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{10, 30, 12}));
}

void SeeScalarElement(svOpenArrayHandle h) {
  SeeInC({svGetArrElemPtr1(h, 1) == nullptr, svGetBitArrElem1(h, 0),
          svGetBitArrElem1(h, 1)});
}

TEST(ActualRepresentation, ADesignsScalarsAreReachedWithoutAnAddress) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void see(input bit b []);\n"
      "  bit v [0:1];\n"
      "  initial begin v[1] = 1; see(v); end\n",
      f, {{"see", CAddress(&SeeScalarElement)}}, "annex_h_12_04_scalars");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1, 0, 1}));
}

}  // namespace
