#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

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

TEST(StreamingWithSim, ARangeOnAMemberArrayStreamsMissingItemsAsNonexistent) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef struct { logic [7:0] f[3]; byte w[1:0]; byte g[3]; } S;\n"
          "  S s;\n"
          "  byte c = 8'hee;\n"
          "  logic [23:0] r, v;\n"
          "  logic [15:0] u;\n"
          "  initial begin\n"
          "    s.f = '{8'h11, 8'h22, 8'h33}; s.g = '{8'h66, 8'h77, 8'h88};\n"
          "    s.w[1] = 8'h44; s.w[0] = 8'h55;\n"
          "    r = {>>{s.f with [2:3], c}};\n"
          "    u = {>>{s.w with [1:0]}};\n"
          "    v = {>>{s.g with [-1:1]}};\n"
          "    $display(\"%h %h %h\", r, u, v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "33xxee 4455 006677\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingWithSim, ARangeOnAnArrayOfHandlesFillsTheObjectsItNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C; byte v; endclass\n"
                 "  class H; C f[2]; C d[]; endclass\n"
                 "  typedef struct { C m[2]; byte z; } S;\n"
                 "  C p[8], q[$], y[];\n"
                 "  H o = new;\n"
                 "  S s;\n"
                 "  byte c;\n"
                 "  initial begin\n"
                 "    foreach (p[i]) p[i] = new;\n"
                 "    o.f[0] = p[0]; o.f[1] = p[1];\n"
                 "    o.d = new[2]; o.d[0] = p[2]; o.d[1] = p[3];\n"
                 "    s.m[0] = p[4]; s.m[1] = p[5];\n"
                 "    q.push_back(p[6]); y = new[1]; y[0] = p[7];\n"
                 "    {>>{o.f with [1:1], o.d with [0 +: 1], s.m with [1], c}} "
                 "= 32'h11223344;\n"
                 "    $display(\"%h %h %h %h\", p[1].v, p[2].v, p[5].v, c);\n"
                 "    {>>{q with [0:0], y with [0], o.f with [0 +: 0], c}} = "
                 "24'h556677;\n"
                 "    $display(\"%h %h %h\", p[6].v, p[7].v, c);\n"
                 "    {>>{o.f with [1:2], c}} = 16'h8899;\n"
                 "    $display(\"%h %h\", p[1].v, c);\n"
                 "    {>>{s.m with [-1:0], c}} = 16'haabb;\n"
                 "    $display(\"%h %h\", p[4].v, c);\n"
                 "    $display(\"%h %h\", p[0].v, p[3].v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11 22 33 44\n"
      "55 66 77\n"
      "88 99\n"
      "aa bb\n"
      "00 00\n");
  for (const int kLine : {19, 21}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "streaming unpack with-range exceeds fixed array bounds",
                      kLine, "11.4.14.4"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(StreamingWithSim, ANegativeRangeInAPackIsReportedInARun) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; byte d[]; byte q[$]; endclass\n"
                       "  byte q[$] = '{8'h11, 8'h22}, d[];\n"
                       "  int i = -1;\n"
                       "  C o = new;\n"
                       "  bit [31:0] r;\n"
                       "  initial begin\n"
                       "    d = new[1]; o.d = new[2]; o.q.push_back(8'h44);\n"
                       "    r = {>>{q with [i:0]}};\n"
                       "    r = {>>{d with [i +: 2]}};\n"
                       "    r = {>>{o.d with [i:1]}};\n"
                       "    r = {>>{o.q with [i +: 1]}};\n"
                       "    r = {>>{q with [0:1]}};\n"
                       "    $display(\"%h\", r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "11220000\n");
  for (const int kLine : {9, 10, 11, 12}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "a with range on a dynamic array or queue shall be non-negative", kLine,
        "11.4.14.4"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(StreamingDynamicDataSim, AQueueLeavesARangeAfterItItsBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  byte q[$], a[3], p[$], e[$];\n"
          "  logic [7:0] l[$];\n"
          "  initial begin\n"
          "    a[2] = 8'h99;\n"
          "    {>>{q, a with [0:1]}} = 32'h11223344;\n"
          "    $display(\"%0d %h %h %h %h\", q.size(), q[1], a[0], a[1], "
          "a[2]);\n"
          "    {>>{q, p with [0 +: 1]}} = 24'h556677;\n"
          "    $display(\"%0d %h %0d %h\", q.size(), q[1], p.size(), p[0]);\n"
          "    {>>{l}} = 16'hx12z;\n"
          "    $display(\"%0d %h %h\", l.size(), l[0], l[1]);\n"
          "    {>>{q}} = e;\n"
          "    $display(\"%0d\", q.size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 22 33 44 99\n"
      "2 66 1 77\n"
      "2 x1 2z\n"
      "0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingDynamicDataSim,
     FixedItemsWiderThanTheStreamBesideAQueueAreAnError) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  byte q[$], d[$], n;\n"
                       "  int i;\n"
                       "  initial begin\n"
                       "    {>>{q, i}} = 8'h11;\n"
                       "    {>>{n, d with [0 +: n], q, i}} = 16'h0022;\n"
                       "    $display(\"done\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "done\n");
  for (const int kLine : {5, 6}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "too few bits in stream for streaming unpack",
                              kLine, "11.4.14.3"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(StreamingDynamicDataSim, AQueueOfStringsTakesWhatIsLeftInOneString) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; string q[$]; endclass\n"
                       "  string q[$], d[];\n"
                       "  byte c;\n"
                       "  C o = new;\n"
                       "  initial begin\n"
                       "    q = '{\"x\", \"y\"};\n"
                       "    {>>{q, c}} = 32'h61626364;\n"
                       "    $display(\"%0d %s %h\", q.size(), q[0], c);\n"
                       "    {>>{c, d}} = 24'h656667;\n"
                       "    $display(\"%h %0d %s\", c, d.size(), d[0]);\n"
                       "    {>>{o.q, c}} = 24'h68696a;\n"
                       "    $display(\"%0d %s %h\", o.q.size(), o.q[0], c);\n"
                       "    {>>{q, c}} = 8'h71;\n"
                       "    $display(\"%0d %h\", q.size(), c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 abc 64\n"
            "65 1 fg\n"
            "1 hi 6a\n"
            "0 71\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingDynamicDataSim, AQueueNamedTwiceKeepsWhatItsLastItemTakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  byte q[$];\n"
                       "  initial begin\n"
                       "    {>>{q with [0 +: 2], q}} = 24'h112233;\n"
                       "    $display(\"%0d %h\", q.size(), q[0]);\n"
                       "    {>>{q, q with [0:0]}} = 24'h445566;\n"
                       "    $display(\"%0d %h %h\", q.size(), q[0], q[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 33\n"
            "2 66 55\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingDynamicDataSim,
     AStringPropertyTakesWhatIsLeftHoweverItsTypeIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef string str_t;\n"
                       "  class A; str_t s; byte z; endclass\n"
                       "  class P #(type T = string);\n"
                       "    T s;\n"
                       "    byte z;\n"
                       "    function void alone(bit [23:0] w);\n"
                       "      {>>{s}} = w;\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  class Q #(type T = int); T s; byte z; endclass\n"
                       "  A a = new;\n"
                       "  P p = new, u = new;\n"
                       "  P #(int) n = new;\n"
                       "  Q #(string) q = new;\n"
                       "  initial begin\n"
                       "    a.s = \"xy\";\n"
                       "    {>>{a}} = 32'h68657903;\n"
                       "    $display(\"%s %h\", a.s, a.z);\n"
                       "    p.s = \"xy\";\n"
                       "    {>>{p}} = 32'h6f6b6c04;\n"
                       "    $display(\"%s %h\", p.s, p.z);\n"
                       "    q.s = \"xy\";\n"
                       "    {>>{q}} = 32'h61626305;\n"
                       "    $display(\"%s %h\", q.s, q.z);\n"
                       "    u.alone(24'h646566);\n"
                       "    $display(\"%s %0d\", u.s, u.s.len());\n"
                       "    {>>{a.s}} = 24'h676869;\n"
                       "    $display(\"%s %0d\", a.s, a.s.len());\n"
                       "    {>>{n}} = 40'h0000000706;\n"
                       "    $display(\"%0d %h\", n.s, n.z);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "hey 03\nokl 04\nabc 05\ndef 3\nghi 3\n7 06\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingDynamicDataSim,
     ABasePropertyATypeParameterMakesAStringTakesWhatIsLeft) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C #(type T = real);\n"
                       "  T x;\n"
                       "endclass\n"
                       "class D4 #(type P = C#(string)) extends P;\n"
                       "  byte k;\n"
                       "endclass\n"
                       "class E extends D4 #(C#(string)); endclass\n"
                       "module t;\n"
                       "  D4 d = new;\n"
                       "  E e = new;\n"
                       "  initial begin\n"
                       "    {>>{d}} = 32'h68657907;\n"
                       "    $display(\"%s %h\", d.x, d.k);\n"
                       "    {>>{e}} = 40'h6f6b6c6108;\n"
                       "    $display(\"%s %h\", e.x, e.k);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "hey 07\nokla 08\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
