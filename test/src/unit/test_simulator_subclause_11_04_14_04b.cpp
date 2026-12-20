#include <gtest/gtest.h>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(StreamingWithSim, ARangeOnAnArrayOfAnotherScopeStreamsItsItems) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  logic [7:0] arr[3];\n"
                 "endpackage\n"
                 "module U;\n"
                 "  byte arr[3], q[$];\n"
                 "  initial begin\n"
                 "    arr = '{8'h11, 8'h22, 8'h33}; q = '{8'h44, 8'h55};\n"
                 "  end\n"
                 "endmodule\n"
                 "module t;\n"
                 "  byte arr[2:0];\n"
                 "  U u();\n"
                 "  if (1) begin : g\n"
                 "    byte arr[3];\n"
                 "    initial arr = '{8'h66, 8'h77, 8'h88};\n"
                 "  end\n"
                 "  logic [39:0] r, s;\n"
                 "  initial begin\n"
                 "    arr[2] = 8'h99; arr[1] = 8'haa; arr[0] = 8'hbb;\n"
                 "    p::arr[2] = 8'hcc;\n"
                 "    #1 r = {>>{u.arr with [1:2], g.arr with [0],\n"
                 "               $root.t.arr with [2:1]}};\n"
                 "    s = {>>{p::arr with [2:3], u.q with [1:2],\n"
                 "            $root.t.u.arr with [0 +: 1]}};\n"
                 "    $display(\"%h %h\", r, s);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "22336699aa ccxx550011\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingWithSim, ARangeOnAnArrayOfAnotherScopeFillsItsItems) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  byte arr[2];\n"
          "endpackage\n"
          "module U;\n"
          "  byte n = 1, v[3], d[];\n"
          "  initial #1 $display(\"%0d %h\", d.size(), d[0]);\n"
          "endmodule\n"
          "module t;\n"
          "  byte c;\n"
          "  U u();\n"
          "  if (1) begin : g\n"
          "    byte arr[2];\n"
          "  end\n"
          "  initial begin\n"
          "    {>>{g.arr with [1], p::arr with [0:0], c}} = 24'h112233;\n"
          "    $display(\"%h%h %h%h %h\", g.arr[0], g.arr[1], p::arr[0],\n"
          "             p::arr[1], c);\n"
          "    {>>{u.n, u.v with [0 +: u.n], c}} = 32'h02aabbcc;\n"
          "    $display(\"%h %h%h%h %h\", u.n, u.v[0], u.v[1], u.v[2], "
          "c);\n"
          "    {>>{u.n, u.d with [0 +: u.n], c}} = 24'h01ddee;\n"
          "    $display(\"%h %h\", u.n, c);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0011 2200 33\n02 aabb00 cc\n01 ee\n1 dd\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
