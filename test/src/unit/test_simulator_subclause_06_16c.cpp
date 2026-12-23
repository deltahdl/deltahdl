#include <gtest/gtest.h>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(StringDataType,
     TheConversionsAndConcatenationsOfTheSubclauseGiveTheirValues) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n  typedef logic [15:0] r_t;\n  r_t r;\n"
          "  integer i = 2;\n  string a, b = \"\", z;\n"
          "  bit [1:4][7:0] h = \"hello\";\n  byte c = \"A\";\n"
          "  bit [10:0] bb = \"\\x41\";\n  bit [11:0] b12 = 12'ha41;\n"
          "  initial begin\n"
          "    a = {\"Hi\", b};\n    r = r_t'(a);\n    b = string'(r);\n"
          "    $display(\"%h %s %0d\", r, b, b.len());\n"
          "    b = {5{\"Hi\"}};\n    a = {i{\"Hi\"}};\n"
          "    $display(\"%s %s\", b, a);\n"
          "    a = {i{b}};\n    $display(\"%0d\", a.len());\n"
          "    a = \"Hi\";\n    a = {a, a};\n    $display(\"%s\", a);\n"
          "    a = \"cough\";\n    a[0] = \"h\";\n    a[1] = \"\\0\";\n"
          "    $display(\"%s\", a);\n"
          "    $display(\"%h %h %h\", h, c, bb);\n"
          "    z = string'(b12);\n"
          "    $display(\"%0d %0d %0d\", z.len(), z[0], z[1]);\n"
          "    z = string'(16'h4100);\n    $display(\"%s %0d\", z, z.len());\n"
          "    z = string'(24'h410042);\n    $display(\"%s\", z);\n"
          "  end\nendmodule\n",
          f),
      "4869 Hi 2\nHiHiHiHiHi HiHi\n20\nHiHi\nhough\n656c6c6f 41 041\n"
      "2 10 65\nA 1\nAB\n");
}

TEST(StringDataType,
     AnEmptyLiteralIsAZeroByteAmongLiteralsAndNothingBesideAString) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n  logic [15:0] r, r2;\n  string b, s = \"H\";\n"
          "  initial begin\n"
          "    r = {\"H\", \"\"};\n    $display(\"%h\", r);\n"
          "    b = {\"H\", \"\"};\n    $display(\"%s %0d\", b, b.len());\n"
          "    b = {\"\", \"H\", \"\"};\n    $display(\"%s %0d\", b, "
          "b.len());\n"
          "    b = {s, \"\"};\n    $display(\"%s %0d\", b, b.len());\n"
          "    $display(\"%0d %0d\", {\"H\", \"\"} == \"H\", {s, \"\"} == "
          "\"H\");\n"
          "    $display(\"%0d\", $bits({\"H\", \"\"}));\n"
          "    r2 = {2{\"\"}};\n    b = {2{\"\"}};\n"
          "    $display(\"%h %0d\", r2, b.len());\n"
          "  end\nendmodule\n",
          f),
      "4800\nH 1\nH 1\nH 1\n0 1\n16\n0000 0\n");
}

TEST(StringDataType, LiteralsAloneCompareAndReplicateAsIntegralValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n  string s = \"b\", q = \"abab\";\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d %0d\", \"b\" > \"ab\", "
                       "s > \"ab\", \"ab\" <= \"b\", s <= \"ab\");\n"
                       "    $display(\"%0d %0d %0d\", $bits({2{\"Hi\"}}), "
                       "{2{\"ab\"}} == \"abab\", q == {2{\"ab\"}});\n"
                       "  end\nendmodule\n",
                       f),
            "0 1 0 0\n32 1 1\n");
}

TEST(StringDataType, ANonConstantZeroMultiplierGivesTheEmptyString) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n  string s = \"q\", b = \"x\";\n  int n = 0;\n"
                 "  initial begin\n    s = {n{b}};\n"
                 "    $display(\"[%s] %0d\", s, s.len());\n"
                 "    s = {n{\"ab\"}};\n    $display(\"[%s]\", s);\n"
                 "  end\nendmodule\n",
                 f),
      "[] 0\n[]\n");
}

TEST(StringDataType, ACharacterIsOneByteWideAndReadsBackIntoAByte) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n  string s = \"\\x80\";\n  byte b;\n"
                       "  initial begin\n    b = s[0];\n"
                       "    $display(\"%0d %0d\", b, $bits(s[0]));\n"
                       "  end\nendmodule\n",
                       f),
            "-128 8\n");
}

TEST(StringDataType, DISABLED_ACharacterIsASignedByteInEveryExpression) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n  string s = \"\\x80\", m = \"\\xff\";\n"
                       "  int n;\n"
                       "  function int f();\n    return m[0];\n  endfunction\n"
                       "  initial begin\n    n = s[0];\n"
                       "    $display(\"%0d %0d %0d %0d\", n, s[0] < 0, f(), "
                       "s[0] + 0);\n"
                       "  end\nendmodule\n",
                       f),
            "-128 1 -1 -128\n");
}

TEST(StringDataType, AWriteBeyondTheLastCharacterLeavesTheStringUnchanged) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n  string a = \"abc\";\n"
                 "  initial begin\n    a[3] = \"d\";\n    a[-1] = \"e\";\n"
                 "    $display(\"%s %0d %0d\", a, a[-1], a[3]);\n"
                 "  end\nendmodule\n",
                 f),
      "abc 0 0\n");
}

TEST(StringDataType, DISABLED_AWriteIntoAnEmptyStringLeavesItEmpty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n  string e = \"\", d;\n"
                 "  initial begin\n    e[0] = \"x\";\n    d[0] = \"y\";\n"
                 "    $display(\"%0d %0d %0d\", e.len(), d.len(), e[0]);\n"
                 "  end\nendmodule\n",
                 f),
      "0 0 0\n");
}

TEST(StringDataType,
     ACharacterOfAMemberElementOrPropertyWrittenThroughAHandleIsSelected) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n  string t = \"AB\";\n  static string ss = \"AB\";\n"
          "  function void w();\n    t[0] = \"Z\";\n  endfunction\nendclass\n"
          "string us = \"AB\";\n"
          "module t;\n  C c = new, d = new;\n"
          "  typedef struct { string s; } S;\n  S st;\n  string arr[2];\n"
          "  initial begin\n    st.s = \"XY\";\n    arr[1] = \"XY\";\n"
          "    c.w();\n    d.t[1] = \"Y\";\n    C::ss[0] = \"Q\";\n"
          "    us[1] = \"U\";\n"
          "    $display(\"%s %s %s %s %0d %0d %0d %0d\", c.t, d.t, C::ss, us, "
          "st.s[1], arr[1][1], c.t.getc(1), us[0]);\n"
          "  end\nendmodule\n",
          f),
      "ZB AY QB AU 89 89 66 65\n");
}

TEST(StringDataType,
     ACharacterOfAStringReachedThroughAScopeOrHierarchyIsSelected) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n  string t = \"AB\";\n  static string ss = \"AB\";\n"
          "  function int g();\n    return t[1];\n  endfunction\nendclass\n"
          "package k;\n  string ps = \"AB\";\nendpackage\n"
          "interface ifc;\n  string s = \"AB\";\nendinterface\n"
          "module t;\n  C c = new;\n  ifc i();\n"
          "  if (1) begin : g\n    string s = \"AB\";\n  end\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", c.t[1], c.g(), C::ss[1], "
          "k::ps[1], i.s[1], g.s[1]);\n"
          "    k::ps[0] = \"P\";\n    i.s[1] = \"I\";\n    g.s[0] = \"G\";\n"
          "    $display(\"%s %s %s\", k::ps, i.s, g.s);\n"
          "  end\nendmodule\n",
          f),
      "66 66 66 66 66 66\nPB AI GB\n");
}

TEST(StringDataType, ACharacterIsSelectedHoweverAPropertyIsNamed) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef string str_t;\n"
          "package k;\n"
          "  class D;\n    static string ds = \"AB\";\n  endclass\n"
          "endpackage\n"
          "class B;\n  string t = \"AB\";\n"
          "  static string ss = \"AB\";\nendclass\n"
          "class E extends B;\n  str_t u = \"AB\";\n"
          "  function void show();\n"
          "    $display(\"%0d %0d %0d %0d %0d\", this.t[1], super.t[1], "
          "B::t[1], ss[1], u[1]);\n"
          "  endfunction\nendclass\n"
          "class H;\n  E e = new;\nendclass\n"
          "class G #(int N = 1);\n  static string gs = \"AB\";\nendclass\n"
          "module t;\n  H h = new;\n  E e = new;\n"
          "  initial begin\n    e.show();\n"
          "    $display(\"%0d %0d %0d %0d %0d\", h.e.t[1], e.ss[1], e.u[1], "
          "k::D::ds[1], G#(3)::gs[1]);\n"
          "    h.e.t[1] = \"Y\";\n    e.ss[0] = \"Q\";\n"
          "    $display(\"%s %s\", h.e.t, B::ss);\n"
          "  end\nendmodule\n",
          f),
      "66 66 66 66 66\n66 66 66 66 66\nAY QB\n");
}

TEST(StringDataType, ACharacterIsSelectedThroughEachHierarchicalName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface ifc;\n  string s = \"AB\";\nendinterface\n"
          "module sub;\n  string s = \"AB\";\n"
          "  function int up();\n    return t.ts[1];\n  endfunction\n"
          "endmodule\n"
          "module t;\n  string ts = \"AB\";\n"
          "  ifc i();\n  virtual ifc v = i;\n  sub u();\n"
          "  function string keep();\n    static string fs = \"AB\";\n"
          "    return fs;\n  endfunction\n"
          "  initial begin : b\n    static string bs = \"AB\";\n  end\n"
          "  initial begin\n    #1;\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", v.s[1], u.s[1], "
          "$root.t.ts[1], b.bs[1], keep.fs[1], u.up());\n"
          "    v.s[0] = \"V\";\n    u.s[0] = \"U\";\n"
          "    $root.t.ts[1] = \"T\";\n    b.bs[1] = \"S\";\n"
          "    keep.fs[0] = \"F\";\n"
          "    $display(\"%s %s %s %s %s\", i.s, u.s, ts, b.bs, keep());\n"
          "  end\nendmodule\n",
          f),
      "66 66 66 66 66 66\nVB UB AT AS FB\n");
}

TEST(StringDataType, AStringAssignedThroughAnyNameTakesItsNewLength) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package k;\n  string ps = \"AB\";\nendpackage\n"
                 "interface ifc;\n  string s = \"AB\";\nendinterface\n"
                 "module sub;\n  string s = \"AB\";\nendmodule\n"
                 "module t;\n  ifc i();\n  sub u();\n"
                 "  if (1) begin : g\n    string s = \"AB\";\n  end\n"
                 "  initial begin\n"
                 "    k::ps = \"longer\";\n    i.s = \"wider\";\n"
                 "    u.s = \"greater\";\n    g.s = {\"A\", \"BC\", \"D\"};\n"
                 "    $display(\"%s %s %s %s\", k::ps, i.s, u.s, g.s);\n"
                 "  end\nendmodule\n",
                 f),
      "longer wider greater ABCD\n");
}

TEST(StringDataType, ACharacterOfAStringMemberIsWrittenInEachPlace) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n  struct { string t; } ps;\nendpackage\n"
          "struct { string t; int k; } us;\n"
          "module m;\n"
          "  typedef struct { string t; int k; } S;\n"
          "  S s, sa[2];\n"
          "  struct { S in; } n;\n"
          "  logic [1:0] xi;\n"
          "  function automatic string edit_local();\n"
          "    S l;\n    l.t = \"fn\"; l.t[0] = \"F\";\n    return l.t;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    s.t = \"abc\"; s.t[1] = \"X\";\n"
          "    s.t[3] = \"Y\"; s.t[xi] = \"Z\"; s.t[0] = 8'h00;\n"
          "    sa[1].t = \"def\"; sa[1].t[2] = \"G\";\n"
          "    n.in.t = \"ghi\"; n.in.t[0] = \"H\";\n"
          "    p::ps.t = \"jk\"; p::ps.t[1] = \"K\";\n"
          "    us.t = \"lm\"; us.t[0] = \"L\";\n"
          "    $display(\"%s %s %s %s %s %s\", s.t, sa[1].t, n.in.t, p::ps.t,\n"
          "             us.t, edit_local());\n"
          "  end\nendmodule\n",
          f),
      "aXc deG Hhi jK Lm Fn\n");
}

TEST(StringDataType, ACharacterOfAStringMemberIsWrittenInEachDesignElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc;\n"
                       "  struct { string t; int k; } s;\n"
                       "  initial begin s.t = \"op\"; s.t[1] = \"P\"; end\n"
                       "endinterface\n"
                       "program prg;\n"
                       "  struct { string t; int k; } s;\n"
                       "  initial begin\n"
                       "    s.t = \"uv\"; s.t[0] = \"U\";\n"
                       "    #3 $display(\"%s\", s.t);\n"
                       "  end\n"
                       "endprogram\n"
                       "module m;\n"
                       "  ifc u();\n"
                       "  prg r();\n"
                       "  if (1) begin : g\n"
                       "    struct { string t; int k; } s;\n"
                       "    initial begin s.t = \"qr\"; s.t[0] = \"Q\"; end\n"
                       "  end\n"
                       "  task automatic edit_task(output string o);\n"
                       "    struct { string t; int k; } l;\n"
                       "    l.t = \"st\"; l.t[1] = \"T\"; o = l.t;\n"
                       "  endtask\n"
                       "  string o;\n"
                       "  initial begin\n"
                       "    #1 u.s.t[0] = \"O\"; g.s.t[1] = \"R\";\n"
                       "    edit_task(o);\n"
                       "    #1 $display(\"%s %s %s\", u.s.t, g.s.t, o);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "OP QR sT\nUv\n");
}

TEST(StringDataType, ACharacterOfAStringMemberHeldByAClassPropertyIsWritten) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct { string t; int k; } S;\n"
          "typedef struct { S in; } N;\n"
          "class P;\n"
          "  S v; N n; static S w;\n"
          "  function void edit();\n"
          "    v.t[0] = \"Y\"; this.v.t[2] = \"W\";\n"
          "  endfunction\n"
          "endclass\n"
          "class X #(type T = int); T v; endclass\n"
          "module m;\n"
          "  P h = new;\n"
          "  X #(S) k = new;\n"
          "  initial begin\n"
          "    h.v.t = \"abc\"; h.v.t[1] = \"X\";\n"
          "    h.v.t[3] = \"Q\"; h.v.t[0] = 8'h00;\n"
          "    h.edit();\n"
          "    P::w.t = \"de\"; P::w.t[0] = \"D\"; h.w.t[1] = \"E\";\n"
          "    h.n.in.t = \"fg\"; h.n.in.t[0] = \"F\";\n"
          "    k.v.t = \"hi\"; k.v.t[1] = \"I\";\n"
          "    $display(\"%s %s %s %s\", h.v.t, P::w.t, h.n.in.t, k.v.t);\n"
          "  end\n"
          "endmodule\n",
          f),
      "YXW DE Fg hI\n");
}

TEST(StringDataType, ANonblockingAssignmentStoresTheWholeString) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package k; string ps; endpackage\n"
          "interface ifc; string s; endinterface\n"
          "module sub; string s; endmodule\n"
          "module t;\n"
          "  string a = \"AB\", b = \"abcdef\", e, sa[2];\n"
          "  event go;\n"
          "  ifc i();\n"
          "  sub u();\n"
          "  if (1) begin : g\n"
          "    string s;\n"
          "  end\n"
          "  initial begin\n"
          "    a <= \"longer\"; b <= \"xy\"; e <= \"first\";\n"
          "    k::ps <= \"package\"; i.s <= \"iface\"; u.s <= \"inst\";\n"
          "    g.s <= \"gen\"; sa[1] <= \"element\";\n"
          "    $display(\"%s %s [%s]\", a, b, e);\n"
          "    #1 $display(\"%s %s %s\", a, b, e);\n"
          "    $display(\"%s %s %s %s %s\", k::ps, i.s, u.s, g.s, sa[1]);\n"
          "    a <= #2 {a, \"!\"};\n"
          "    b <= @(go) \"later!\";\n"
          "    a = \"\";\n"
          "    #1 $display(\"[%s] %s\", a, b);\n"
          "    -> go;\n"
          "    #2 $display(\"%s %s %0d\", a, b, a.len());\n"
          "    a <= \"\";\n"
          "    #1 $display(\"[%s] %0d\", a, a.len());\n"
          "  end\n"
          "endmodule\n",
          f),
      "AB abcdef []\n"
      "longer xy first\n"
      "package iface inst gen element\n"
      "[] xy\n"
      "longer! later! 7\n"
      "[] 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringDataType, ANonblockingAssignmentWritesOneCharacter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package k; string ps; endpackage\n"
          "interface ifc; string s; endinterface\n"
          "module sub; string s; endmodule\n"
          "module t;\n"
          "  string a = \"abcd\", c = \"??\", sa[2], m[2][1];\n"
          "  int n = 1, past = 4, under = -1;\n"
          "  integer unknown;\n"
          "  logic [7:0] lo;\n"
          "  ifc i();\n"
          "  sub u();\n"
          "  if (1) begin : g\n"
          "    string s;\n"
          "  end\n"
          "  initial begin\n"
          "    sa[1] = \"efgh\"; m[1][0] = \"ijkl\"; k::ps = \"mnop\";\n"
          "    i.s = \"qrst\"; u.s = \"uvwx\"; g.s = \"yz01\";\n"
          "    a[n] <= \"B\"; n = 3;\n"
          "    a[past] <= \"Q\"; a[under] <= \"Q\"; a[unknown] <= \"Q\";\n"
          "    a[0] <= 8'h00;\n"
          "    sa[1][2] <= \"G\"; m[1][0][0] <= \"I\"; k::ps[3] <= \"P\";\n"
          "    i.s[1] <= \"R\"; u.s[0] <= \"U\"; g.s[1] <= \"Z\";\n"
          "    {c[0], lo} <= 16'h4521;\n"
          "    $display(\"%s\", a);\n"
          "    #1 $display(\"%s %s %s %s\", a, sa[1], m[1][0], k::ps);\n"
          "    $display(\"%s %s %s %s %h\", i.s, u.s, g.s, c, lo);\n"
          "  end\n"
          "endmodule\n",
          f),
      "abcd\n"
      "aBcd efGh Ijkl mnoP\n"
      "qRst Uvwx yZ01 E? 21\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringDataType, AContinuousAssignmentFollowsAStringOfAnyLength) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  string src = \"ab\", s, d, e[1];\n"
                 "  assign s = src;\n"
                 "  assign #1 d = {src, \"!\"};\n"
                 "  assign e[0] = src;\n"
                 "  initial begin\n"
                 "    #3 $display(\"%s %s %s %0d\", s, d, e[0], s.len());\n"
                 "    src = \"a longer one\";\n"
                 "    #3 $display(\"%s %s %s %0d\", s, d, e[0], s.len());\n"
                 "    src = \"x\";\n"
                 "    #3 $display(\"%s %s %s %0d\", s, d, e[0], s.len());\n"
                 "    src = \"\";\n"
                 "    #3 $display(\"[%s] %s [%s] %0d\", s, d, e[0], s.len());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "ab ab! ab 2\n"
      "a longer one a longer one! a longer one 12\n"
      "x x! x 1\n"
      "[] ! [] 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalStringSim, AnAssignmentTakesTheWholeChosenString) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  string s = \"ab\", n = \"ab\", one = \"a long string\", two = "
          "\"x\";\n"
          "  bit c = 1, d = 1;\n"
          "  initial begin\n"
          "    s = c ? \"longer than eight\" : \"x\";\n"
          "    n <= c ? one : two;\n"
          "    #1 $display(\"[%s] %0d [%s] %0d\", s, s.len(), n, n.len());\n"
          "    s = \"ab\"; n = \"ab\"; c = 0;\n"
          "    s = c ? \"x\" : one;\n"
          "    n <= c ? two : \"another long one\";\n"
          "    #1 $display(\"[%s] %0d [%s] %0d\", s, s.len(), n, n.len());\n"
          "    s = c ? one : \"q\";\n"
          "    n <= c ? \"a long literal\" : two;\n"
          "    #1 $display(\"[%s] %0d [%s] %0d\", s, s.len(), n, n.len());\n"
          "    s = d ? (c ? one : \"deepest of the three\") : two;\n"
          "    n <= c ? \"x\" : d ? one : \"y\";\n"
          "    #1 $display(\"[%s] %0d [%s] %0d\", s, s.len(), n, n.len());\n"
          "  end\n"
          "endmodule\n",
          f),
      "[longer than eight] 17 [a long string] 13\n"
      "[a long string] 13 [another long one] 16\n"
      "[q] 1 [x] 1\n"
      "[deepest of the three] 20 [a long string] 13\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalStringSim, EveryKindOfDriveTakesTheWholeChosenString) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module sub(input var string s);\n"
          "endmodule\n"
          "module t;\n"
          "  string whole, f = \"ab\", p = \"ab\", src = \"a long source\";\n"
          "  bit c = 1;\n"
          "  assign whole = c ? src : \"none\";\n"
          "  sub u(.s(c ? \"a value for a port\" : src));\n"
          "  initial begin\n"
          "    force f = c ? src : \"none\";\n"
          "    assign p = c ? \"assigned at length\" : src;\n"
          "    #1 $display(\"%s|%s|%s|%s\", whole, u.s, f, p);\n"
          "    c = 0;\n"
          "    #1 $display(\"%s|%s|%s|%s\", whole, u.s, f, p);\n"
          "    src = \"a source that grew longer\"; c = 1;\n"
          "    #1 $display(\"%s|%s|%s|%s\", whole, u.s, f, p);\n"
          "  end\n"
          "endmodule\n",
          f),
      "a long source|a value for a port|a long source|assigned at length\n"
      "none|a long source|none|a long source\n"
      "a source that grew longer|a value for a port|a source that grew "
      "longer|assigned at length\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalStringSim, AnElementTakesTheWholeChosenString) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  string fixed[2], dyn[], aa[string], q[$] = {\"z\"};\n"
          "  string one = \"a long string\", two = \"x\";\n"
          "  bit c = 1;\n"
          "  initial begin\n"
          "    dyn = new[1];\n"
          "    fixed[0] = c ? one : two;\n"
          "    fixed[1] <= c ? \"a nonblocking element\" : two;\n"
          "    dyn[0] = c ? \"a dynamic element\" : one;\n"
          "    aa[\"k\"] = c ? \"an associative one\" : \"x\";\n"
          "    q[0] = c ? one : \"x\";\n"
          "    q.push_back(c ? \"a pushed element\" : two);\n"
          "    #1 $display(\"%s|%s|%s\", fixed[0], fixed[1], dyn[0]);\n"
          "    $display(\"%s|%s|%s\", aa[\"k\"], q[0], q[1]);\n"
          "    c = 0;\n"
          "    aa[\"k\"] = c ? \"x\" : one;\n"
          "    dyn[0] = c ? one : two;\n"
          "    $display(\"%s|%s|%0d\", aa[\"k\"], dyn[0], dyn[0].len());\n"
          "  end\n"
          "endmodule\n",
          f),
      "a long string|a nonblocking element|a dynamic element\n"
      "an associative one|a long string|a pushed element\n"
      "a long string|x|1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalStringSim, AMemberAndAPropertyTakeTheWholeChosenString) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  string p = \"ab\";\n"
                       "  static string sp = \"ab\";\n"
                       "  function void set(bit c, string v); p = c ? v : "
                       "\"none\"; endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  typedef struct { int n; string m; } rec_t;\n"
                       "  rec_t r;\n"
                       "  C h = new;\n"
                       "  string one = \"a long string\";\n"
                       "  bit c = 1;\n"
                       "  initial begin\n"
                       "    r.m = c ? \"a member of a structure\" : one;\n"
                       "    h.p = c ? one : \"x\";\n"
                       "    C::sp = c ? \"a static property\" : \"x\";\n"
                       "    $display(\"%s|%s|%s\", r.m, h.p, C::sp);\n"
                       "    r.m = c ? one : \"x\";\n"
                       "    h.set(1, \"set from within a method\");\n"
                       "    $display(\"%s|%s\", r.m, h.p);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "a member of a structure|a long string|a static property\n"
            "a long string|set from within a method\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalStringSim,
     AnInitializerAReturnedValueAndAnArgumentTakeTheWholeChosenString) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  bit c = 1;\n"
          "  string first = c ? \"an initial value\" : \"x\";\n"
          "  function automatic string pick(bit b);\n"
          "    pick = \"ab\";\n"
          "    return b ? \"a returned string\" : \"x\";\n"
          "  endfunction\n"
          "  function automatic int size(string s); return s.len(); "
          "endfunction\n"
          "  initial begin\n"
          "    automatic string own = c ? \"a value of a block\" : first;\n"
          "    $display(\"%s|%s\", first, own);\n"
          "    $display(\"%s|%s\", pick(1), pick(0));\n"
          "    $display(\"%0d %0d\", size(c ? \"fourteen chars\" : \"x\"), "
          "size(c ? own : \"x\"));\n"
          "  end\n"
          "endmodule\n",
          f),
      "an initial value|a value of a block\n"
      "a returned string|x\n"
      "14 18\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalStringSim,
     AnAmbiguousConditionGivesEqualStringsOrTheEmptyString) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  logic x = 1'bx;\n"
                "  string a = \"the same text\", b = \"the same text\", o = "
                "\"other\", r[7];\n"
                "  initial begin\n"
                "    foreach (r[i]) r[i] = \"ab\";\n"
                "    r[0] = x ? a : b;\n"
                "    r[1] = x ? a : o;\n"
                "    r[2] = x ? \"the same text\" : a;\n"
                "    r[3] = x ? a : \"the same text\";\n"
                "    r[4] = x ? \"a different text\" : a;\n"
                "    r[5] = x ? a : \"a different text\";\n"
                "    r[6] = x ? \"equal literals\" : \"equal literals\";\n"
                "    foreach (r[i]) $display(\"[%s] %0d\", r[i], r[i].len());\n"
                "  end\n"
                "endmodule\n",
                f),
            "[the same text] 13\n"
            "[] 0\n"
            "[the same text] 13\n"
            "[the same text] 13\n"
            "[] 0\n"
            "[] 0\n"
            "[equal literals] 14\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
