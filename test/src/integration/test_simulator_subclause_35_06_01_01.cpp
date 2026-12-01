#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "helpers_dpi_c_binding.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

int SumOfOpenArray(const svOpenArrayHandle h) {
  int sum = 0;
  for (int i = svLow(h, 1); i <= svHigh(h, 1); ++i) {
    auto* element = static_cast<int*>(svGetArrElemPtr1(h, i));
    if (element != nullptr) sum += *element;
  }
  return sum * 100 + svSize(h, 1);
}

int32_t OpenArraySum(const char* decl, const char* fill, const char* actual) {
  return IntVariableAfterRun(
      std::string("module top;\n"
                  "  import \"DPI-C\" function int c_sum(input "
                  "int a []);\n") +
          decl +
          "  int r;\n"
          "  initial begin\n" +
          fill + "    r = c_sum(" + actual +
          ");\n"
          "  end\n"
          "endmodule\n",
      {{"c_sum", reinterpret_cast<void*>(&SumOfOpenArray)}},
      "subclause_35_06_01_01_open", "r");
}

TEST(DpiOpenArrayInADesign, DISABLED_ADynamicArrayActualFillsAnOpenFormal) {
  EXPECT_EQ(OpenArraySum("  int d [];\n", "    d = '{4, 5, 6};\n", "d"), 1503);
}

TEST(DpiOpenArrayInADesign,
     DISABLED_ADynamicArrayResizedBetweenCallsSizesTheFormal) {
  EXPECT_EQ(OpenArraySum("  int d [];\n",
                         "    d = '{4, 5, 6};\n    void'(c_sum(d));\n"
                         "    d = new[5](d);\n",
                         "d"),
            1505);
}

TEST(DpiOpenArrayInADesign, AnEmptyDynamicArrayGivesAnOpenFormalNoElements) {
  EXPECT_EQ(OpenArraySum("  int d [];\n", "    r = 7;\n", "d"), 0);
}

TEST(DpiOpenArrayInADesign, AFixedArrayWithOffsetBoundsFillsAnOpenFormal) {
  EXPECT_EQ(OpenArraySum("  int s [2:4];\n", "    s = '{1, 2, 3};\n", "s"),
            603);
}

}  // namespace
