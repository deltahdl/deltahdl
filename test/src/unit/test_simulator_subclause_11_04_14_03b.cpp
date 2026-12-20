#include <gtest/gtest.h>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(StreamingUnpackSim, AnArrayOfAnotherScopeTakesItsElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  byte arr[2];\n"
                 "endpackage\n"
                 "module U;\n"
                 "  byte arr[2];\n"
                 "endmodule\n"
                 "module t;\n"
                 "  byte arr[2], c;\n"
                 "  U u();\n"
                 "  if (1) begin : g\n"
                 "    byte arr[2];\n"
                 "  end\n"
                 "  initial begin\n"
                 "    {>>{u.arr, p::arr, g.arr, $root.t.arr, c}} =\n"
                 "        72'h112233445566778899;\n"
                 "    $display(\"%h%h %h%h\", u.arr[0], u.arr[1], p::arr[0],\n"
                 "             p::arr[1]);\n"
                 "    $display(\"%h%h %h%h %h\", g.arr[0], g.arr[1], arr[0],\n"
                 "             arr[1], c);\n"
                 "    {<<byte{$root.t.u.arr, c}} = 24'haabbcc;\n"
                 "    $display(\"%h%h %h\", u.arr[0], u.arr[1], c);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1122 3344\n5566 7788 99\nccbb aa\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, VariableSizeItemsOfAnotherScopeTakeWhatIsLeft) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct { string s; byte q[$]; byte z; } S;\n"
          "module U;\n"
          "  string s, t[2];\n"
          "  S r;\n"
          "  initial begin\n"
          "    t[1] = \"old\"; r.q = '{8'h77};\n"
          "    #2 $display(\"%s %s %0d %s %0d %h\", s, t[0], t[1].len(),\n"
          "                r.s, r.q.size(), r.z);\n"
          "  end\n"
          "endmodule\n"
          "module t;\n"
          "  byte c, d, e;\n"
          "  U u();\n"
          "  if (1) begin : g\n"
          "    byte q[2][$];\n"
          "    initial begin\n"
          "      q[1].push_back(8'h77);\n"
          "      #3 $display(\"%0d %h %h %0d\", q[0].size(), q[0][0],\n"
          "                  q[0][1], q[1].size());\n"
          "    end\n"
          "  end\n"
          "  initial begin\n"
          "    #1 {>>{u.s, c}} = 24'h616263;\n"
          "    {>>{u.t, d}} = 24'h646566;\n"
          "    {>>{g.q, e}} = 24'h010203;\n"
          "    {>>{u.r}} = 40'h6768696a0b;\n"
          "    $display(\"%h %h %h\", c, d, e);\n"
          "  end\n"
          "endmodule\n",
          f),
      "63 66 03\nab de 0 ghij 0 0b\n2 01 02 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AHandleOfAnotherScopeHasItsObjectFilled) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C; byte a, b; endclass\n"
                 "module U;\n"
                 "  C h = new, hs[2];\n"
                 "  initial begin\n"
                 "    hs[1] = new;\n"
                 "    #2 $display(\"%h%h %0d %h%h\", h.a, h.b, hs[0] == null,\n"
                 "                hs[1].a, hs[1].b);\n"
                 "  end\n"
                 "endmodule\n"
                 "module t;\n"
                 "  byte h, c;\n"
                 "  U u();\n"
                 "  initial begin\n"
                 "    #1 {>>{u.h, u.hs, c}} = 40'h1122334455;\n"
                 "    $display(\"%h\", c);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "55\n1122 1 3344\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AStructuresArrayOfStructuresIsUnpackedMemberByMember) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef struct { byte n; string t; } E;\n"
          "  typedef struct { byte n; byte q[$]; } F;\n"
          "  typedef struct { E w [2]; byte z; } S;\n"
          "  typedef struct { F w [2]; byte z; } R;\n"
          "  class C; S s; endclass\n"
          "  C o = new;\n"
          "  S s, v;\n"
          "  R r;\n"
          "  E e, d;\n"
          "  F a, b;\n"
          "  bit [31:0] x, y;\n"
          "  bit [39:0] u;\n"
          "  initial begin\n"
          "    s.z = 8'hee; r.z = 8'hdd;\n"
          "    {>>{s.w}} = 32'h01616202;\n"
          "    e = s.w[0]; d = s.w[1];\n"
          "    $display(\"%h %s %h %0d %h\", e.n, e.t, d.n, d.t.len(), s.z);\n"
          "    {>>{o.s.w}} = 40'h0363646504;\n"
          "    v = o.s; e = v.w[0]; d = v.w[1];\n"
          "    $display(\"%h %s %h %0d\", e.n, e.t, d.n, d.t.len());\n"
          "    {>>{r.w}} = 32'h05060708;\n"
          "    a = r.w[0]; b = r.w[1];\n"
          "    $display(\"%h %0d %h %h %0d %h\", a.n, a.q.size(), a.q[1], "
          "b.n,\n"
          "             b.q.size(), r.z);\n"
          "    x = {>>{s.w}}; u = {>>{o.s.w}}; y = {>>{r.w}};\n"
          "    $display(\"%h %h %h\", x, u, y);\n"
          "  end\n"
          "endmodule\n",
          f),
      "01 ab 02 0 ee\n03 cde 04 0\n05 2 07 08 0 dd\n"
      "01616202 0363646504 05060708\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
