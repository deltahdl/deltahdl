#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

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

TEST(StreamingUnpackSim, AStructuresHandlesHaveTheirObjectsFilled) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C; byte a, b; endclass\n"
                 "  typedef struct { C h; byte z; } S;\n"
                 "  typedef struct { C m[int]; byte z; } A;\n"
                 "  C x = new, y = new;\n"
                 "  S s;\n"
                 "  A a;\n"
                 "  initial begin\n"
                 "    s.h = x;\n"
                 "    {>>{s}} = 24'h112233;\n"
                 "    $display(\"%h %h %h\", x.a, x.b, s.z);\n"
                 "    a.m[5] = y; a.m[2] = x;\n"
                 "    {>>{a}} = 40'h4455667788;\n"
                 "    $display(\"%h %h %h %h %h\", x.a, x.b, y.a, y.b, a.z);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11 22 33\n"
      "44 55 66 77 88\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AForcedStringKeepsItsTextUntilItsRelease) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string s;\n"
                       "  byte c;\n"
                       "  initial begin\n"
                       "    force s = \"held\";\n"
                       "    {>>{s, c}} = 24'h616263;\n"
                       "    $display(\"%s %h\", s, c);\n"
                       "    release s;\n"
                       "    {>>{s, c}} = 24'h646566;\n"
                       "    $display(\"%s %h\", s, c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "held 63\n"
            "de 66\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AnObjectsArraysOfVariableSizeItemsTakeWhatIsLeft) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { byte n; byte d[$]; } S;\n"
                 "  class A; string a[2]; byte z; endclass\n"
                 "  class W; S w[2]; endclass\n"
                 "  class Q; byte n; byte q[$]; byte f[2]; endclass\n"
                 "  A a = new;\n"
                 "  W w = new;\n"
                 "  Q q = new;\n"
                 "  S e, d;\n"
                 "  initial begin\n"
                 "    {>>{a}} = 24'h616205;\n"
                 "    $display(\"%s %0d %h\", a.a[0], a.a[1].len(), a.z);\n"
                 "    {>>{w}} = 32'h01020304;\n"
                 "    e = w.w[0]; d = w.w[1];\n"
                 "    $display(\"%h %0d %h %h %h %0d\", e.n, e.d.size(), "
                 "e.d[0], e.d[1], d.n,\n"
                 "             d.d.size());\n"
                 "    {>>{q}} = 40'h0102030405;\n"
                 "    $display(\"%h %0d %h %h %h %h\", q.n, q.q.size(), "
                 "q.q[0], q.q[1], q.f[0],\n"
                 "             q.f[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "ab 0 05\n"
      "01 2 02 03 04 0\n"
      "01 2 02 03 04 05\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AnObjectsFirstUnusedQueueTakesWhatIsLeft) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class T; string s[$]; byte z; endclass\n"
                       "  class B; byte q[$]; endclass\n"
                       "  class D extends B; byte q[$]; byte z; endclass\n"
                       "  T h = new;\n"
                       "  D d = new;\n"
                       "  B b;\n"
                       "  initial begin\n"
                       "    {>>{h}} = 24'h616205;\n"
                       "    $display(\"%0d %s %h\", h.s.size(), h.s[0], h.z);\n"
                       "    b = d;\n"
                       "    {>>{d}} = 24'h112233;\n"
                       "    $display(\"%0d %h %h %0d %h\", b.q.size(), b.q[0], "
                       "b.q[1],\n"
                       "             d.q.size(), d.z);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 ab 05\n"
            "2 11 22 0 33\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AStaticArrayOfQueuesWakesTheProcessesReadingIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C; static byte x[2][$]; endclass\n"
                 "  initial begin\n"
                 "    wait (C::x[0].size() == 2);\n"
                 "    $display(\"%0d %h %h\", $time, C::x[0][0], C::x[0][1]);\n"
                 "  end\n"
                 "  initial #3 {>>{C::x}} = 16'h1122;\n"
                 "endmodule\n",
                 f),
      "3 11 22\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AMemberKeepsItsXBitsAndAStringNoZeroByte) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { logic [7:0] l; byte q[$]; } S;\n"
                       "  S s;\n"
                       "  string t;\n"
                       "  byte c;\n"
                       "  initial begin\n"
                       "    {>>{s}} = 16'hx1ab;\n"
                       "    $display(\"%h %0d %h\", s.l, s.q.size(), s.q[0]);\n"
                       "    {>>{t, c}} = 32'h61006263;\n"
                       "    $display(\"%s %0d %h\", t, t.len(), c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "x1 1 ab\n"
            "ab 2 63\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AnElementOfVariableSizeTakesWhatIsLeft) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { byte n; string t; } E;\n"
                 "  E w[2], e, d;\n"
                 "  string st[2];\n"
                 "  byte c;\n"
                 "  initial begin\n"
                 "    w[0].t = \"keep\"; st[0] = \"x\"; st[1] = \"old\";\n"
                 "    {>>{w[1], c}} = 32'h01616203;\n"
                 "    e = w[1]; d = w[0];\n"
                 "    $display(\"%h %s %h %s\", e.n, e.t, c, d.t);\n"
                 "    {>>{st[1], c}} = 24'h646504;\n"
                 "    $display(\"%s %s %h\", st[0], st[1], c);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "01 ab 03 keep\n"
      "x de 04\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, ANestedClassFillsTheStaticsOfItsEnclosingClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Outer;\n"
                       "  static byte a;\n"
                       "  static logic [15:0] w;\n"
                       "  class Inner;\n"
                       "    function void take(bit [31:0] v);\n"
                       "      byte c;\n"
                       "      {>>{a, w, c}} = v;\n"
                       "      $display(\"%h\", c);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "endclass\n"
                       "module t;\n"
                       "  Outer::Inner in = new;\n"
                       "  initial begin\n"
                       "    in.take(32'h11223344);\n"
                       "    $display(\"%h %h\", Outer::a, Outer::w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "44\n"
            "11 2233\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, ANullVirtualInterfaceAsATargetIsReported) {
  for (const char* targets : {"v.b, c", "v.arr with [0:0], c", "v.b, q"}) {
    SimFixture f;
    RunCapture(std::string("interface I; byte b; byte arr[2]; endinterface\n"
                           "module t;\n"
                           "  virtual I v;\n"
                           "  byte c, q[$];\n"
                           "  initial {>>{") +
                   targets +
                   "}} = 16'h1122;\n"
                   "endmodule\n",
               f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "reference through a null virtual interface", 5,
                              "25.9"))
        << targets;
  }
}

}  // namespace
