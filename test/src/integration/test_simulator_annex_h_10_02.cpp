#include <gtest/gtest.h>

#include <cstdint>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

struct TwoInts {
  int a;
  int b;
};

void FillFromAStruct(int i, const TwoInts* s, svLogicVecVal* o) {
  o[0] = {static_cast<uint32_t>(i), 0};
  o[1] = {static_cast<uint32_t>(s->a * 100 + s->b), 0xF0000000U};
}

TEST(DpiBinaryCompatibility, AVectorOutputStandsBesideAnIntAndAStruct) {
  SimFixture f;
  RunModuleWithC(
      "  typedef struct { int a; int b; } two;\n"
      "  import \"DPI-C\" function void fill(input int i, input two s,\n"
      "      output logic [63:0] o);\n"
      "  two s;\n"
      "  logic [63:0] o;\n"
      "  bit ok;\n"
      "  initial begin\n"
      "    s.a = 3; s.b = 4;\n"
      "    fill(17, s, o);\n"
      "    ok = o === 64'hz000_0130_0000_0011;\n"
      "  end\n",
      f, {{"fill", CAddress(&FillFromAStruct)}}, "annex_h_10_02_vector");
  EXPECT_EQ(DesignValue(f, "ok"), 1U);
}

}  // namespace
