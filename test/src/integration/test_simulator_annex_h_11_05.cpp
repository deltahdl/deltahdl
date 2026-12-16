#include <gtest/gtest.h>

#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

void SwapFieldsOfAPackedStruct(svLogicVecVal* v) {
  svLogicVecVal field = {0xFFFFFF00U, 0};
  svGetPartselLogic(&field, v, 4, 8);
  SeeInC({field.aval, field.bval});
  svPutPartselLogic(v, svLogicVecVal{0x3U, 0x2U}, 12, 2);
  svPutBitselLogic(v, 0, sv_z);
}

TEST(DpiCanonicalUtilities, TheUtilitiesWorkOnAPackedStructOfADesign) {
  SimFixture f;
  RunModuleWithC(
      "  typedef struct packed { logic [3:0] hi; logic [7:0] mid;\n"
      "                          logic [3:0] lo; } ps;\n"
      "  import \"DPI-C\" function void swap(inout ps v);\n"
      "  ps v;\n"
      "  bit ok;\n"
      "  initial begin\n"
      "    v = 16'b0000_1x0z_0110_1111;\n"
      "    swap(v);\n"
      "    ok = v === 16'b00x1_1x0z_0110_111z;\n"
      "  end\n",
      f, {{"swap", CAddress(&SwapFieldsOfAPackedStruct)}},
      "annex_h_11_05_swap");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{0xFFFFFFC6, 0x50}));
  EXPECT_EQ(DesignValue(f, "ok"), 1U);
}

void SeeTwoStateParts(const svBitVecVal* v, const svBitVecVal* u,
                      const svBitVecVal* n) {
  svBitVecVal part[1] = {0};
  svGetPartselBit(part, v, 28, 8);
  SeeInC({part[0] & 0xFFU});
  svGetPartselBit(part, u, 4, 4);
  SeeInC({part[0] & 0xFU});
  SeeInC({svGetBitselBit(n, 0), svGetBitselBit(n, 1), svGetBitselBit(n, 7)});
}

TEST(DpiCanonicalUtilities, TwoStateVectorsAndUnionsOfADesignAreSelectedFrom) {
  SimFixture f;
  RunModuleWithC(
      "  typedef union packed { bit [7:0] bits; byte b; } either;\n"
      "  import \"DPI-C\" function void see(input bit [39:0] v,\n"
      "      input either u, input bit [-1:-8] n);\n"
      "  bit [39:0] v = 40'h0a_5000_0000;\n"
      "  either u;\n"
      "  bit [-1:-8] n;\n"
      "  initial begin\n"
      "    u.bits = 8'hc3; n[-8] = 1; n[-1] = 1;\n"
      "    see(v, u, n);\n"
      "  end\n",
      f, {{"see", CAddress(&SeeTwoStateParts)}}, "annex_h_11_05_two_state");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{0xA5, 0xC, 1, 0, 1}));
}

void SeePartOf(const svLogicVecVal* v, int start) {
  svLogicVecVal part[1] = {{0, 0}};
  svGetPartselLogic(part, v, start, 4);
  SeeInC({part[0].aval & 0xFU, part[0].bval & 0xFU});
}

void SeeFourStateParts(const svLogicVecVal* l, const svLogicVecVal* r,
                       const svLogicVecVal* i, const svLogicVecVal* t) {
  SeePartOf(l, 2);
  SeePartOf(r, 2);
  SeePartOf(i, 28);
  SeePartOf(t, 30);
}

TEST(DpiCanonicalUtilities, FourStateVectorsOfADesignAreSelectedFrom) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void see(input logic [7:0] l,\n"
      "      input reg [7:0] r, input integer i, input time t);\n"
      "  logic [7:0] l = 8'b0010_xz01;\n"
      "  reg [7:0] r = 8'b0001_zx01;\n"
      "  integer i = -7;\n"
      "  time t = 64'h1_8000_0000;\n"
      "  initial see(l, r, i, t);\n",
      f, {{"see", CAddress(&SeeFourStateParts)}}, "annex_h_11_05_four_state");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{0xA, 3, 5, 3, 0xF, 0, 6, 0}));
}

}  // namespace
