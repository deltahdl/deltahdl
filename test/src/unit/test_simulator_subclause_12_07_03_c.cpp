#include <gtest/gtest.h>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ForeachPropertySim, ThePackedDimensionsOfAPropertyAreWalked) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class B;\n"
                       "  logic [2:0] v;\n"
                       "endclass\n"
                       "class C extends B;\n"
                       "  typedef bit [1:0] pair_t;\n"
                       "  static logic [0:1] s;\n"
                       "  pair_t [3:2] w;\n"
                       "  function void walk();\n"
                       "    foreach (v[i]) $write(\"%0d \", i);\n"
                       "    foreach (w[i, j]) $write(\"%0d%0d \", i, j);\n"
                       "    foreach (w[, j]) $write(\"_%0d \", j);\n"
                       "    foreach (s[i]) $write(\"%0d \", i);\n"
                       "    $display(\"\");\n"
                       "  endfunction\n"
                       "  task pace();\n"
                       "    foreach (v[i]) #1 $write(\"%0d \", i);\n"
                       "    foreach (this.w[i]) $write(\"%0d \", i);\n"
                       "    foreach (super.v[i]) $write(\"%0d \", i);\n"
                       "    $display(\"%0t\", $time);\n"
                       "  endtask\n"
                       "endclass\n"
                       "module t;\n"
                       "  C c = new;\n"
                       "  logic [4:0] v;\n"
                       "  initial begin\n"
                       "    c.walk();\n"
                       "    c.pace();\n"
                       "    foreach (c.v[i]) $write(\"%0d \", i);\n"
                       "    foreach (c.w[i, j]) $write(\"%0d%0d \", i, j);\n"
                       "    foreach (C::s[i]) $write(\"%0d \", i);\n"
                       "    $display(\"\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 1 0 31 30 21 20 _1 _0 0 1 \n"
            "2 1 0 3 2 2 1 0 3\n"
            "2 1 0 31 30 21 20 0 1 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachPropertySim, TheCharactersOfAStringPropertyAreWalked) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  string n = \"abc\", none;\n"
                       "  static string s = \"xy\";\n"
                       "  function void walk();\n"
                       "    foreach (n[i]) $write(\"%0d \", i);\n"
                       "    foreach (none[i]) $write(\"never \");\n"
                       "    $display(\"\");\n"
                       "  endfunction\n"
                       "  task pace();\n"
                       "    foreach (s[i]) #1 $write(\"%0d \", i);\n"
                       "    foreach (none[i]) $write(\"never \");\n"
                       "    $display(\"%0t\", $time);\n"
                       "  endtask\n"
                       "endclass\n"
                       "module t;\n"
                       "  C c = new;\n"
                       "  string n = \"abcdef\";\n"
                       "  initial begin\n"
                       "    c.walk();\n"
                       "    c.pace();\n"
                       "    foreach (c.n[i]) $write(\"%0d \", i);\n"
                       "    foreach (C::s[i]) $write(\"%0d \", i);\n"
                       "    $display(\"\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 1 2 \n0 1 2\n0 1 2 0 1 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachPropertySim, AHandleThatHidesAnInstanceNamesItsOwnProperties) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  logic [1:0] v;\n"
                       "  int d [2][$];\n"
                       "  logic [1:0] q [3:2];\n"
                       "endclass\n"
                       "module leaf;\n"
                       "  logic [5:0] v;\n"
                       "  int d [3];\n"
                       "  int q [2][$];\n"
                       "endmodule\n"
                       "module t;\n"
                       "  leaf u();\n"
                       "  C c = new;\n"
                       "  function automatic void walk(C u);\n"
                       "    foreach (u.v[i]) $write(\"%0d \", i);\n"
                       "    foreach (u.d[i, j]) $write(\"%0d%0d \", i, j);\n"
                       "    foreach (u.q[i, b]) $write(\"%0d%0d \", i, b);\n"
                       "    $display(\"\");\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    c.d[1].push_back(4);\n"
                       "    c.d[1].push_back(5);\n"
                       "    walk(c);\n"
                       "    begin\n"
                       "      automatic C u = c;\n"
                       "      foreach (u.v[i]) $write(\"%0d \", i);\n"
                       "      foreach (u.d[i, j]) $write(\"%0d%0d \", i, j);\n"
                       "      foreach (u.q[i, b]) $write(\"%0d%0d \", i, b);\n"
                       "      $display(\"\");\n"
                       "    end\n"
                       "    foreach (u.v[i]) $write(\"%0d \", i);\n"
                       "    foreach (u.d[i]) $write(\"%0d \", i);\n"
                       "    $display(\"\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 0 10 11 31 30 21 20 \n"
            "1 0 10 11 31 30 21 20 \n"
            "5 4 3 2 1 0 0 1 2 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
