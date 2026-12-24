#include <gtest/gtest.h>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(StreamingConcatSim, AnArrayOfAnotherScopeStreamsItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  byte arr[2];\n"
                       "endpackage\n"
                       "module U;\n"
                       "  byte arr[2];\n"
                       "endmodule\n"
                       "module t;\n"
                       "  typedef bit [15:0] W;\n"
                       "  typedef byte A[2];\n"
                       "  byte arr[2], d[2];\n"
                       "  U u();\n"
                       "  if (1) begin : g\n"
                       "    byte arr[2];\n"
                       "  end\n"
                       "  bit [63:0] r;\n"
                       "  bit [15:0] c;\n"
                       "  initial begin\n"
                       "    arr[0] = 8'haa; arr[1] = 8'hbb;\n"
                       "    u.arr[0] = 8'h11; u.arr[1] = 8'h22;\n"
                       "    p::arr[0] = 8'h33; p::arr[1] = 8'h44;\n"
                       "    g.arr[0] = 8'h55; g.arr[1] = 8'h66;\n"
                       "    r = {>>{u.arr, p::arr, g.arr, $root.t.arr}};\n"
                       "    $display(\"%h\", r);\n"
                       "    r = {<<byte{$root.t.u.arr, u.arr[1]}};\n"
                       "    $display(\"%h\", r);\n"
                       "    c = W'(u.arr); d = A'(p::arr);\n"
                       "    $display(\"%h %h %h\", c, d[0], d[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "112233445566aabb\n2222110000000000\n1122 33 44\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, VariableSizeItemsOfAnotherScopeStreamTheirElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef struct { string s; byte q[$]; byte z; } S;\n"
                       "module U;\n"
                       "  string t[2], s;\n"
                       "  S r;\n"
                       "  initial begin\n"
                       "    t[0] = \"ab\"; t[1] = \"c\"; s = \"z\";\n"
                       "    r.s = \"d\"; r.q = '{8'h04, 8'h05}; r.z = 8'h06;\n"
                       "  end\n"
                       "endmodule\n"
                       "module t;\n"
                       "  U u();\n"
                       "  if (1) begin : g\n"
                       "    byte q[2][$];\n"
                       "    initial begin\n"
                       "      q[0].push_back(8'h01);\n"
                       "      q[1].push_back(8'h02); q[1].push_back(8'h03);\n"
                       "    end\n"
                       "  end\n"
                       "  bit [87:0] r;\n"
                       "  initial begin\n"
                       "    #1 r = {>>{u.t, g.q, u.s, u.r}};\n"
                       "    $display(\"%h\", r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "6162630102037a64040506\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AHandleOfAnotherScopeStreamsItsObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  class D; byte d = 8'h33; endclass\n"
                 "  D h;\n"
                 "endpackage\n"
                 "class C;\n"
                 "  byte a, b;\n"
                 "  function new(byte x); a = x; b = x + 1; endfunction\n"
                 "endclass\n"
                 "module U;\n"
                 "  C h, hs[2];\n"
                 "  initial begin h = new(8'h11); hs[1] = new(8'h21); end\n"
                 "endmodule\n"
                 "module t;\n"
                 "  byte h;\n"
                 "  U u();\n"
                 "  if (1) begin : g\n"
                 "    C h;\n"
                 "    initial h = new(8'h41);\n"
                 "  end\n"
                 "  p::D d = new;\n"
                 "  bit one = 1;\n"
                 "  bit [71:0] r;\n"
                 "  bit [47:0] s;\n"
                 "  initial begin\n"
                 "    p::h = d;\n"
                 "    #1 r = {>>{u.h, u.hs, p::h, g.h, $root.t.u.h}};\n"
                 "    s = {>>{u.hs[1], one ? u.h : g.h, one ? null : u.h,\n"
                 "            one ? g.h : null}};\n"
                 "    $display(\"%h %h\", r, s);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "111221223341421112 212211124142\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AConditionalAndAKeyedArrayStreamWhatTheyName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C; byte m[int]; byte k[string]; endclass\n"
          "  byte a = 8'h11, b = 8'h22, m[int][int], k[string][int];\n"
          "  bit one = 1;\n"
          "  C o = new;\n"
          "  bit [31:0] r, s;\n"
          "  bit [63:0] v;\n"
          "  initial begin\n"
          "    r = {>>{one ? a : b, one ? b : a}};\n"
          "    o.m[7] = 8'h44; o.m[2] = 8'h33;\n"
          "    o.k[\"b\"] = 8'h66; o.k[\"a\"] = 8'h55;\n"
          "    s = {>>{o.m, o.k}};\n"
          "    m[2][5] = 8'h03; m[2][1] = 8'h02; m[1][9] = 8'h01;\n"
          "    k[\"b\"][0] = 8'h06; k[\"a\"][4] = 8'h05; k[\"a\"][3] = 8'h04;\n"
          "    v = {>>{m, k}};\n"
          "    $display(\"%h %h %h\", r, s, v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "11220000 33445566 0102030405060000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AStructuresArrayOfHandlesStreamsEachObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C; byte a, b; endclass\n"
                 "  typedef struct { C h[2]; byte z; } S;\n"
                 "  C x = new, y = new;\n"
                 "  S s;\n"
                 "  bit [71:0] r;\n"
                 "  initial begin\n"
                 "    x.a = 8'h11; x.b = 8'h22; y.a = 8'h33; y.b = 8'h44;\n"
                 "    s.h[0] = x; s.h[1] = y; s.z = 8'h55;\n"
                 "    r = {>>{s.h, s}};\n"
                 "    $display(\"%h\", r);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "112233441122334455\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AnUnwrittenVariableSizeMemberStreamsNothing) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { byte n; byte m[int]; byte q[$]; "
                       "string t; byte z; } S;\n"
                       "  S s;\n"
                       "  byte c = 8'h77;\n"
                       "  bit [31:0] r;\n"
                       "  initial begin\n"
                       "    s.n = 8'h01; s.z = 8'h02;\n"
                       "    r = {>>{s, c}};\n"
                       "    $display(\"%h\", r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "01027700\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AnObjectsUnusedQueueStreamsNothing) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class Q; byte n; byte q[$]; string s[$]; byte f[2]; "
                       "endclass\n"
                       "  Q o = new;\n"
                       "  bit [23:0] r;\n"
                       "  bit [39:0] w;\n"
                       "  initial begin\n"
                       "    o.n = 8'h01; o.f[0] = 8'h04; o.f[1] = 8'h05;\n"
                       "    r = {>>{o}};\n"
                       "    o.q.push_back(8'h02); o.s.push_back(\"a\");\n"
                       "    w = {>>{o}};\n"
                       "    $display(\"%h %h\", r, w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "010405 0102610405\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AStructuresQueueOfStructuresStreamsEachElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { byte a; byte b; } E;\n"
                       "  typedef struct { E q[$]; byte z; } S;\n"
                       "  E e;\n"
                       "  S s;\n"
                       "  bit [39:0] r;\n"
                       "  initial begin\n"
                       "    e.a = 8'h01; e.b = 8'h02; s.q.push_back(e);\n"
                       "    e.a = 8'h03; e.b = 8'h04; s.q.push_back(e);\n"
                       "    s.z = 8'h05;\n"
                       "    r = {>>{s}};\n"
                       "    $display(\"%h\", r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0102030405\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, TheSizeOfAPackagesQueueStreamsAsAnInt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  int q [$] = '{1, 2, 3};\n"
                       "endpackage\n"
                       "module t;\n"
                       "  int x, y;\n"
                       "  initial begin\n"
                       "    x = {<< 8 {p::q.size}};\n"
                       "    y = {<< 8 {p::q.size()}};\n"
                       "    $display(\"%h %h\", x, y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "03000000 03000000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
