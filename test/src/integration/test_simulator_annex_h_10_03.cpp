#include <gtest/gtest.h>

#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

struct IntAndSixtyFour {
  int a;
  int b[64];
};

void SeeSixtyFour(const IntAndSixtyFour* s) {
  SeeInC({s->a, s->b[0], s->b[1], s->b[63]});
}

TEST(DpiSourceCompatibility, AMembersArrayStartsAtItsLowestIndex) {
  SimFixture f;
  RunModuleWithC(
      "  typedef struct { int a; int b [65:2]; } record;\n"
      "  import \"DPI-C\" function void see(input record r);\n"
      "  record r;\n"
      "  initial begin\n"
      "    r.a = 5;\n"
      "    foreach (r.b[i]) r.b[i] = i * 3;\n"
      "    see(r);\n"
      "  end\n",
      f, {{"see", CAddress(&SeeSixtyFour)}}, "annex_h_10_03_member_array");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{5, 6, 9, 195}));
}

void AskForAVector() {
  auto make = NamedExport<void (*)(int, svLogicVecVal*)>("make_vector");
  if (make == nullptr) return;
  svLogicVecVal o[2] = {{0, 0}, {0, 0}};
  make(9, o);
  SeeInC({o[0].aval, o[0].bval, o[1].aval, o[1].bval});
}

TEST(DpiSourceCompatibility, AnExportGivesAVectorBesideAnIntInput) {
  SimFixture f;
  RunModuleWithC(
      "  export \"DPI-C\" function make_vector;\n"
      "  import \"DPI-C\" context function void ask();\n"
      "  function void make_vector(input int i, output logic [63:0] o);\n"
      "    o = {1'b1, 27'b0, 4'bzzzz, i};\n"
      "  endfunction\n"
      "  initial ask();\n",
      f, {{"ask", CAddress(&AskForAVector)}}, "annex_h_10_03_export");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{9, 0, 0x80000000LL, 0xF}));
}

}  // namespace
