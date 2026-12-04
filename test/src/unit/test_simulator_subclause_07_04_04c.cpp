#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

// Every actual below holds the three arrays '{1, 2}, '{3, 4} and '{5, 6}.
// A formal holding each of them reads 3326 here: three arrays, then d[1][0],
// d[0][1] and d[2][1]. A formal holding only the outer placeholders reads no
// element back, and one sized in int elements counts six.
std::string RowsRead(std::string_view size) {
  return std::string(size) + " * 1000 + d[1][0] * 100 + d[0][1] * 10 + d[2][1]";
}

std::string Reader(std::string_view name, std::string_view formal) {
  return "  function automatic int " + std::string(name) + "(input " +
         std::string(formal) + ");\n    return " + RowsRead("d.size()") +
         ";\n  endfunction\n";
}

std::string FillDynamic() {
  return "    a = new[3];\n"
         "    a[0] = '{1, 2}; a[1] = '{3, 4}; a[2] = '{5, 6};\n";
}

TEST(ArrayTypedefFormalSim, ADynamicFormalOfAnArrayTypedefHoldsEachArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int TI [2];\n"
                       "  int a [][2];\n"
                       "  int r;\n" +
                           Reader("f", "TI d []") + Reader("g", "int d [][2]") +
                           "  task automatic tk(input TI d [], output int o);\n"
                           "    o = " +
                           RowsRead("d.size()") +
                           ";\n"
                           "  endtask\n"
                           "  initial begin\n" +
                           FillDynamic() +
                           "    tk(a, r);\n"
                           "    $display(\"%0d %0d %0d\", f(a), g(a), r);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "3326 3326 3326\n");
}

TEST(ArrayTypedefFormalSim, AQueueFormalOfAnArrayTypedefHoldsEachArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int TI [2];\n"
                 "  int q [$][2];\n" +
                     Reader("f", "TI d [$]") + Reader("g", "int d [$][2]") +
                     "  initial begin\n"
                     "    q.push_back('{1, 2}); q.push_back('{3, 4});\n"
                     "    q.push_back('{5, 6});\n"
                     "    $display(\"%0d %0d\", f(q), g(q));\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "3326 3326\n");
}

TEST(ArrayTypedefFormalSim, ATypedefFromAPackageOrTheUnitShapesTheFormal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef int UT [2];\n"
                       "package P; typedef int TI [2]; endpackage\n"
                       "module t;\n"
                       "  int a [][2];\n" +
                           Reader("f", "P::TI d []") + Reader("g", "UT d []") +
                           "  initial begin\n" + FillDynamic() +
                           "    $display(\"%0d %0d\", f(a), g(a));\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "3326 3326\n");
}

TEST(ArrayTypedefFormalSim, ASubroutineOutsideTheModuleHoldsEachArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef int UT [2];\n" + Reader("uf", "UT d []") +
                           "package P;\n"
                           "  typedef int PT [2];\n" +
                           Reader("pf", "PT d []") +
                           "endpackage\n"
                           "module t;\n"
                           "  typedef int TI [2];\n"
                           "  class C;\n"
                           "    static function int cf(input TI d []);\n"
                           "      return " +
                           RowsRead("d.size()") +
                           ";\n"
                           "    endfunction\n"
                           "  endclass\n"
                           "  int a [][2];\n"
                           "  initial begin\n" +
                           FillDynamic() +
                           "    $display(\"%0d %0d %0d\", uf(a), P::pf(a), "
                           "C::cf(a));\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "3326 3326 3326\n");
}

TEST(ArrayTypedefFormalSim, AFixedFormalOfAnArrayTypedefHoldsEachArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int TI [2];\n"
                       "  int a [3][2] = '{'{1, 2}, '{3, 4}, '{5, 6}};\n"
                       "  function automatic int f(input TI d [3]);\n"
                       "    return " +
                           RowsRead("$size(d)") +
                           ";\n"
                           "  endfunction\n"
                           "  function automatic int g(input int d [3][2]);\n"
                           "    return " +
                           RowsRead("$size(d)") +
                           ";\n"
                           "  endfunction\n"
                           "  initial $display(\"%0d %0d\", f(a), g(a));\n"
                           "endmodule\n",
                       f),
            "3326 3326\n");
}

}  // namespace
