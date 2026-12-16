#include <gtest/gtest.h>

#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

struct OneInt {
  int n;
};

void SeeThreeForms(const int* a, const OneInt* s, const svBitVecVal* u) {
  SeeInC({a[0], s->n, u[0]});
}

TEST(DpiDirectAccess, AnArrayAStructAndAUnionCrossInOneCall) {
  SimFixture f;
  RunModuleWithC(
      "  typedef struct { int n; } one;\n"
      "  typedef union packed { bit [31:0] bits; int n; } either;\n"
      "  import \"DPI-C\" function void see(input int a [1], input one s,\n"
      "      input either u);\n"
      "  int a [1];\n"
      "  one s;\n"
      "  either u;\n"
      "  initial begin a[0] = 4; s.n = 5; u.n = 6; see(a, s, u); end\n",
      f, {{"see", CAddress(&SeeThreeForms)}}, "annex_h_11_03_forms");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{4, 5, 6}));
}

}  // namespace
