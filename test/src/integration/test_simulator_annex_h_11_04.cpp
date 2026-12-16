#include <gtest/gtest.h>

#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

void ChangeBytes(char* b) {
  SeeInC({b[0], b[7]});
  b[0] = 11;
  b[7] = 18;
}

TEST(DpiSizedArrayAccess, ANegativeRangeStartsAtItsLowestIndex) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void change(inout byte b [-1:-8]);\n"
      "  byte b [-1:-8];\n"
      "  bit ok;\n"
      "  initial begin\n"
      "    foreach (b[i]) b[i] = byte'(i);\n"
      "    change(b);\n"
      "    ok = b[-8] == 11 && b[-2] == -2 && b[-1] == 18;\n"
      "  end\n",
      f, {{"change", CAddress(&ChangeBytes)}}, "annex_h_11_04_negative");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{-8, -1}));
  EXPECT_EQ(DesignValue(f, "ok"), 1U);
}

void GiveVectors(svBitVecVal (*o)[2]) {
  o[0][0] = 1;
  o[0][1] = 2;
  o[1][0] = 3;
  o[1][1] = 4;
}

TEST(DpiSizedArrayAccess, AnOutputArrayOfVectorsIsWrittenByChunk) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void give(output bit [63:0] o [0:1]);\n"
      "  bit [63:0] o [0:1];\n"
      "  bit ok;\n"
      "  initial begin\n"
      "    give(o);\n"
      "    ok = o[0] == 64'h2_0000_0001 && o[1] == 64'h4_0000_0003;\n"
      "  end\n",
      f, {{"give", CAddress(&GiveVectors)}}, "annex_h_11_04_vectors");
  EXPECT_EQ(DesignValue(f, "ok"), 1U);
}

void SeeTimesLongintsAndIntegers(const svLogicVecVal (*t)[2],
                                 const long long* l, const svLogicVecVal* i) {
  SeeInC({t[0][0].aval, t[0][1].aval, t[1][0].aval, t[1][1].aval, l[0], l[1],
          i[0].aval, i[1].aval, i[1].bval});
}

TEST(DpiSizedArrayAccess, TimesLongintsAndIntegersHaveTheirElementsLayout) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void see(input time t [2],\n"
      "      input longint l [2], input integer i [2]);\n"
      "  time t [2];\n"
      "  longint l [2];\n"
      "  integer i [2];\n"
      "  initial begin\n"
      "    t[0] = 64'h1_0000_0005; t[1] = 64'h2_0000_0006;\n"
      "    l[0] = -5; l[1] = 64'd5000000000;\n"
      "    i[0] = -7; i[1] = 32'h0000_00xx;\n"
      "    see(t, l, i);\n"
      "  end\n",
      f, {{"see", CAddress(&SeeTimesLongintsAndIntegers)}},
      "annex_h_11_04_elements");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{5, 1, 6, 2, -5, 5000000000LL,
                                               0xFFFFFFF9LL, 0xFF, 0xFF}));
}

}  // namespace
