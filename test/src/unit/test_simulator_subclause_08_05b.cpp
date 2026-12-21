#include <gtest/gtest.h>

#include <initializer_list>
#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"

namespace {

TEST(ObjectPropertySim,
     UnpackedStructPropertyMembersWrittenAndReadThroughAHandle) {
  EXPECT_EQ(RunAndGet("typedef struct { int f; int g; } pair_t;\n"
                      "class C;\n"
                      "  pair_t p;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int out;\n"
                      "  initial begin\n"
                      "    static C c = new;\n"
                      "    c.p.f = 3;\n"
                      "    c.p.g = 12;\n"
                      "    out = c.p.f * 100 + c.p.g;\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            312u);
}

TEST(ObjectPropertySim, UnpackedStructPropertyMembersWrittenAndReadInMethods) {
  EXPECT_EQ(RunAndGet("typedef struct { int f; int g; } pair_t;\n"
                      "class C;\n"
                      "  pair_t p;\n"
                      "  function void setf(int x); p.f = x; endfunction\n"
                      "  function void setg(int x); p.g = x; endfunction\n"
                      "  function int sum(); return p.f * 100 + p.g; "
                      "endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int out;\n"
                      "  initial begin\n"
                      "    static C c = new;\n"
                      "    c.setf(7);\n"
                      "    c.setg(25);\n"
                      "    out = c.sum();\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            725u);
}

TEST(ObjectPropertySim,
     UnpackedStructPropertyMemberWrittenThroughAHandleReadInAMethod) {
  EXPECT_EQ(RunAndGet("typedef struct { int f; int g; } pair_t;\n"
                      "class C;\n"
                      "  pair_t p;\n"
                      "  function int sum(); return p.f + p.g; endfunction\n"
                      "  function void setg(int x); p.g = x; endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int out;\n"
                      "  initial begin\n"
                      "    static C c = new;\n"
                      "    c.p.f = 3;\n"
                      "    c.setg(12);\n"
                      "    out = c.p.f * 1000 + c.p.g * 10 + c.sum();\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            3135u);
}

TEST(ObjectPropertySim, PackageScopedEnumPropertyHoldsItsInitializer) {
  EXPECT_EQ(RunAndGet("package pk;\n"
                      "  typedef enum {LOW, MED = 2, HIGH} sev_t;\n"
                      "endpackage\n"
                      "class C;\n"
                      "  pk::sev_t s = pk::MED;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int out;\n"
                      "  initial begin\n"
                      "    static C c = new;\n"
                      "    out = c.s * 10;\n"
                      "    c.s = pk::HIGH;\n"
                      "    out = out + c.s;\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            23u);
}

TEST(ObjectPropertySim, PackageScopedEnumReturnedByAMethod) {
  EXPECT_EQ(RunAndGet("package pk;\n"
                      "  typedef enum {LOW, MED = 2, HIGH} sev_t;\n"
                      "endpackage\n"
                      "class C;\n"
                      "  pk::sev_t s = pk::MED;\n"
                      "  function pk::sev_t cur(); return s; endfunction\n"
                      "  function pk::sev_t top();\n"
                      "    s = pk::HIGH;\n"
                      "    return s;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int out;\n"
                      "  initial begin\n"
                      "    static C c = new;\n"
                      "    out = c.cur() * 100;\n"
                      "    out = out + c.top() * 10;\n"
                      "    out = out + c.cur();\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            233u);
}

TEST(ObjectPropertySim, ElementsOfAStructPropertysArrayMember) {
  const char* src =
      "module t;\n"
      "  typedef struct { int a; byte data[3]; } pkt_t;\n"
      "  class C;\n"
      "    pkt_t s;\n"
      "    function void fill(); s.data[2] = 9; s.data[0] = 4; endfunction\n"
      "    function int get(); return s.data[2]; endfunction\n"
      "    function int get_this(); return this.s.data[0]; endfunction\n"
      "  endclass\n"
      "  C h;\n"
      "  int d2, d0, d1, g, gt;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    h.fill();\n"
      "    h.s.data[1] = 7;\n"
      "    d2 = h.s.data[2];\n"
      "    d0 = h.s.data[0];\n"
      "    d1 = h.s.data[1];\n"
      "    g = h.get();\n"
      "    gt = h.get_this();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "d2"), 9u);
  EXPECT_EQ(RunAndGet(src, "d0"), 4u);
  EXPECT_EQ(RunAndGet(src, "d1"), 7u);
  EXPECT_EQ(RunAndGet(src, "g"), 9u);
  EXPECT_EQ(RunAndGet(src, "gt"), 4u);
}

TEST(ObjectPropertySim, DynamicArrayPropertyOfStructsInAMethod) {
  const char* src =
      "module t;\n"
      "  typedef struct { int a; int b; } s_t;\n"
      "  class C;\n"
      "    s_t d[];\n"
      "    function void fill(); d = new[2]; d[1].a = 11; endfunction\n"
      "  endclass\n"
      "  s_t d[];\n"
      "  C h;\n"
      "  int n, a1, md;\n"
      "  initial begin\n"
      "    d = new[3];\n"
      "    h = new;\n"
      "    h.fill();\n"
      "    n = h.d.size();\n"
      "    a1 = h.d[1].a;\n"
      "    md = d.size();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "n"), 2u);
  EXPECT_EQ(RunAndGet(src, "a1"), 11u);
  EXPECT_EQ(RunAndGet(src, "md"), 3u);
}

TEST(ObjectPropertySim, AssociativeArrayPropertyOfStructMemberWrites) {
  const char* src =
      "module t;\n"
      "  typedef struct { int x; int y; } pt_t;\n"
      "  class C;\n"
      "    pt_t m[string];\n"
      "    function void fill(); m[\"a\"].x = 3; m[\"a\"].y = 4; "
      "endfunction\n"
      "  endclass\n"
      "  C h;\n"
      "  int ax, ay, bx, n;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    h.fill();\n"
      "    h.m[\"b\"].x = 9;\n"
      "    ax = h.m[\"a\"].x;\n"
      "    ay = h.m[\"a\"].y;\n"
      "    bx = h.m[\"b\"].x;\n"
      "    n = h.m.num();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "ax"), 3u);
  EXPECT_EQ(RunAndGet(src, "ay"), 4u);
  EXPECT_EQ(RunAndGet(src, "bx"), 9u);
  EXPECT_EQ(RunAndGet(src, "n"), 2u);
}

TEST(ObjectPropertySim, PatternInitializerOfArrayPropertyFillsEachElement) {
  auto v = RunAndGet(
      "module t;\n"
      "  class C;\n"
      "    int f[4] = '{5, 1, 8, 3};\n"
      "  endclass\n"
      "  C h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    result = h.f[0] * 1000 + h.f[1] * 100 + h.f[2] * 10 + h.f[3];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 5183u);
}

TEST(ObjectPropertySim, PatternAssignedToArrayPropertyInAMethodIsStored) {
  auto v = RunAndGet(
      "module t;\n"
      "  class C;\n"
      "    int a[3];\n"
      "    function new(); a = '{1, 2, 3}; endfunction\n"
      "  endclass\n"
      "  C h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    result = h.a[0] * 100 + h.a[1] * 10 + h.a[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 123u);
}

TEST(ObjectPropertySim, KeyedAndReplicatedPatternsIntoArrayPropertyViaHandle) {
  auto v = RunAndGet(
      "module t;\n"
      "  class C; int a[3]; int r[3]; endclass\n"
      "  C h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    h.a = '{1:9, default:1};\n"
      "    h.r = '{3{3}};\n"
      "    result = (h.a[0] * 100 + h.a[1] * 10 + h.a[2]) * 10 + h.r[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1913u);
}

TEST(ObjectPropertySim, DefaultPatternIntoStructPropertyViaHandleFillsAll) {
  auto v = RunAndGet(
      "module t;\n"
      "  typedef struct { int x; int y; } st;\n"
      "  class C; st s; endclass\n"
      "  C h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    h.s = '{default:8};\n"
      "    result = h.s.x * 10 + h.s.y;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 88u);
}

TEST(ObjectPropertySim, KeyedPatternIntoStructPropertyInAMethodFillsAll) {
  auto v = RunAndGet(
      "module t;\n"
      "  typedef struct { int x; int y; } st;\n"
      "  class C;\n"
      "    st s;\n"
      "    function void f(); s = '{x:6, default:1}; endfunction\n"
      "  endclass\n"
      "  C h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    h.f();\n"
      "    result = h.s.x * 10 + h.s.y;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 61u);
}

TEST(ObjectPropertySim, WriteThroughChainedHandleIsTheObjectsProperty) {
  auto v = RunAndGet(
      "module t;\n"
      "  class Inner;\n"
      "    int k;\n"
      "    function int getk(); return k; endfunction\n"
      "  endclass\n"
      "  class Holder; Inner d; endclass\n"
      "  Holder h; Inner i;\n"
      "  int result;\n"
      "  initial begin\n"
      "    h = new; h.d = new;\n"
      "    h.d.k = 64;\n"
      "    i = h.d;\n"
      "    result = h.d.getk() * 1000 + i.k;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 64064u);
}

TEST(ObjectPropertySim, StringArrayPropertyElementsWrittenFromOutside) {
  auto v = RunAndGet(
      "class C;\n"
      "  string inst[2];\n"
      "  static string names[2];\n"
      "  string sd[];\n"
      "  function void set(); inst[0] = \"in\"; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    h = new; h.set();\n"
      "    h.inst[1] = \"ab\"; C::names[0] = \"s\";\n"
      "    h.sd = new[1]; h.sd[0] = \"dy\";\n"
      "    result = (h.inst[0] == \"in\") + 10 * (h.inst[1] == \"ab\") +\n"
      "             100 * (C::names[0] == \"s\") + 1000 * (h.sd[0] == \"dy\") "
      "+\n"
      "             10000 * h.inst[1].len();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 21111u);
}

TEST(ObjectPropertySim, StructurePropertyPrintsAsPatternWithP) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef struct { int a; int b; } GS;\n"
                       "class Box;\n"
                       "  GS s;\n"
                       "  function void set(); s.b = 5; s.a = 3; endfunction\n"
                       "  function void show(); $display(\"m=%p\", s); "
                       "endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  Box b;\n"
                       "  initial begin\n"
                       "    b = new; b.set(); b.show();\n"
                       "    $display(\"h=%p\", b.s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "m='{a:3, b:5}\nh='{a:3, b:5}\n");
}

constexpr const char* kOptBox =
    "typedef union tagged { void None; int Some; } Opt;\n"
    "class Box;\n"
    "  Opt o;\n"
    "  function void set(int v); o = tagged Some (v); endfunction\n"
    "  function void clear(); o = tagged None; endfunction\n"
    "  function string describe();\n"
    "    case (o) matches\n"
    "      tagged Some .v : return $sformatf(\"some %0d\", v);\n"
    "      tagged None : return \"none\";\n"
    "    endcase\n"
    "    return \"?\";\n"
    "  endfunction\n"
    "  function void show(); $display(\"%p\", o); endfunction\n"
    "  function int bad(); return o.None; endfunction\n"
    "endclass\n";

TEST(ObjectPropertySim, TaggedUnionPropertyPrintsItsTagWithP) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kOptBox) +
                           "module t;\n"
                           "  Box b, c;\n"
                           "  initial begin\n"
                           "    b = new; c = new; b.set(9); c.set(4);\n"
                           "    b.show(); $display(\"%p\", c.o);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "'{Some:9}\n'{Some:4}\n");
}

TEST(ObjectPropertySim, ShallowCopyKeepsTaggedUnionPropertyTag) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::string(kOptBox) + "module t;\n"
                                        "  Box b, c;\n"
                                        "  initial begin\n"
                                        "    b = new; b.set(9);\n"
                                        "    c = new b;\n"
                                        "    $display(\"%p %p\", b.o, c.o);\n"
                                        "    c.clear();\n"
                                        "    $display(\"%s %s\", b.describe(), "
                                        "c.describe());\n"
                                        "  end\n"
                                        "endmodule\n",
                 f),
      "'{Some:9} '{Some:9}\nsome 9 none\n");
}

TEST(ObjectPropertySim, TaggedUnionPropertyMatchesItsTagInMethod) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kOptBox) +
                           "module t;\n"
                           "  Box b;\n"
                           "  initial begin\n"
                           "    b = new; b.set(9); $display(\"%s\", "
                           "b.describe());\n"
                           "    b.clear(); $display(\"%s\", b.describe());\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "some 9\nnone\n");
}

TEST(ObjectPropertySim, TaggedUnionPropertyMismatchedReadIsReported) {
  SimFixture f;
  RunCapture(std::string(kOptBox) +
                 "module t;\n"
                 "  Box b;\n"
                 "  int r;\n"
                 "  initial begin b = new; b.set(9); r = b.bad(); end\n"
                 "endmodule\n",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'None' of "
                            "tagged union 'o' which currently has tag 'Some'",
                            14, "11.9"));
}

TEST(ObjectPropertySim, PropertiesOfTheRemainingDataTypesHoldTheirValues) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "interface bus_if; logic [3:0] sig; endinterface\n"
      "typedef struct packed { logic [3:0] hi; logic [3:0] lo; } ps_t;\n"
      "typedef union packed { logic [7:0] w; ps_t s; } pu_t;\n"
      "class C;\n"
      "  event ev;\n"
      "  chandle ch;\n"
      "  virtual bus_if vif;\n"
      "  shortreal sr;\n"
      "  time tm;\n"
      "  longint li;\n"
      "  byte by;\n"
      "  shortint si;\n"
      "  ps_t ps;\n"
      "  pu_t pu;\n"
      "  int fa [3];\n"
      "  mailbox #(int) mb;\n"
      "  semaphore sm;\n"
      "endclass\n"
      "module t;\n"
      "  bus_if b();\n"
      "  int r_ev, r_ch, r_vif, r_sr, r_tm, r_li, r_by, r_si;\n"
      "  int r_ps, r_pu, r_fa, r_mb, r_sm;\n"
      "  C c = new;\n"
      "  initial begin\n"
      "    int x;\n"
      "    c.vif = b;\n"
      "    b.sig = 4'd9;\n"
      "    fork\n"
      "      begin @(c.ev); r_ev = 1; end\n"
      "      #1 -> c.ev;\n"
      "    join\n"
      "    r_ch = (c.ch == null);\n"
      "    r_vif = c.vif.sig;\n"
      "    c.sr = 1.5; r_sr = (c.sr == 1.5);\n"
      "    c.tm = 64'd5000000000; r_tm = (c.tm == 64'd5000000000);\n"
      "    c.li = -64'sd3; r_li = (c.li < 0);\n"
      "    c.by = 8'hff; r_by = (c.by == -1);\n"
      "    c.si = 16'h8000; r_si = (c.si < 0);\n"
      "    c.ps = 8'hA5; r_ps = c.ps.hi;\n"
      "    c.pu.w = 8'h3C; r_pu = c.pu.s.lo;\n"
      "    c.fa[2] = 7; r_fa = c.fa[2];\n"
      "    c.mb = new; c.mb.put(11); c.mb.get(x); r_mb = x;\n"
      "    c.sm = new(2); r_sm = c.sm.try_get(2);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  for (const char* name :
       {"r_ev", "r_ch", "r_sr", "r_tm", "r_li", "r_by", "r_si", "r_sm"}) {
    EXPECT_EQ(f.ctx.FindVariable(name)->value.ToUint64(), 1u) << name;
  }
  EXPECT_EQ(f.ctx.FindVariable("r_vif")->value.ToUint64(), 9u);
  EXPECT_EQ(f.ctx.FindVariable("r_ps")->value.ToUint64(), 10u);
  EXPECT_EQ(f.ctx.FindVariable("r_pu")->value.ToUint64(), 12u);
  EXPECT_EQ(f.ctx.FindVariable("r_fa")->value.ToUint64(), 7u);
  EXPECT_EQ(f.ctx.FindVariable("r_mb")->value.ToUint64(), 11u);
}

TEST(ObjectPropertySim, PropertyAndEnumNameThroughAHandleInEachPlace) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class P;\n"
      "  typedef enum {ERR_OVERFLOW = 10, ERR_UNDERFLOW = 1123} e_t;\n"
      "  int v;\n"
      "endclass\n"
      "package k;\n"
      "  function automatic int f(P p);\n"
      "    p.v = p.v + 1;\n"
      "    return p.v + p.ERR_UNDERFLOW;\n"
      "  endfunction\n"
      "endpackage\n"
      "function automatic int uf(P p);\n"
      "  p.v = p.v * 2;\n"
      "  return p.v + p.ERR_OVERFLOW;\n"
      "endfunction\n"
      "class Q;\n"
      "  function int m(P o);\n"
      "    o.v = o.v - 3;\n"
      "    return o.v + o.ERR_OVERFLOW;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  P p = new;\n"
      "  Q q = new;\n"
      "  int r1, r2, r3, r4, r5, r6;\n"
      "  task tk(output int o);\n"
      "    p.v = 40;\n"
      "    o = p.v + p.ERR_UNDERFLOW;\n"
      "  endtask\n"
      "  initial begin\n"
      "    tk(r1);\n"
      "    r2 = k::f(p);\n"
      "    r3 = uf(p);\n"
      "    r4 = q.m(p);\n"
      "    r5 = (p.ERR_OVERFLOW == P::ERR_OVERFLOW) &&\n"
      "         (p.ERR_UNDERFLOW == P::ERR_UNDERFLOW);\n"
      "  end\n"
      "  if (1) begin : gb\n"
      "    initial #1 r6 = p.v + p.ERR_OVERFLOW;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r1")->value.ToUint64(), 1163u);
  EXPECT_EQ(f.ctx.FindVariable("r2")->value.ToUint64(), 1164u);
  EXPECT_EQ(f.ctx.FindVariable("r3")->value.ToUint64(), 92u);
  EXPECT_EQ(f.ctx.FindVariable("r4")->value.ToUint64(), 89u);
  EXPECT_EQ(f.ctx.FindVariable("r5")->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("r6")->value.ToUint64(), 89u);
}

TEST(ObjectPropertySim, EnumNameThroughAHandleThatIsNotAVariable) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class P;\n"
      "  typedef enum {ERR_OVERFLOW = 10, ERR_UNDERFLOW = 1123} e_t;\n"
      "endclass\n"
      "class Q;\n"
      "  P peer;\n"
      "  function int m1(); return peer.ERR_OVERFLOW; endfunction\n"
      "  function int m2(); return this.peer.ERR_UNDERFLOW; endfunction\n"
      "  function int m3(P o); return o.ERR_OVERFLOW; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  P p = new;\n"
      "  P pa[2];\n"
      "  Q q = new;\n"
      "  int r1, r2, r3, r4, r5;\n"
      "  initial begin\n"
      "    q.peer = p;\n"
      "    pa[1] = p;\n"
      "    r1 = q.m1();\n"
      "    r2 = q.m2();\n"
      "    r3 = pa[1].ERR_OVERFLOW;\n"
      "    r4 = q.peer.ERR_UNDERFLOW;\n"
      "    r5 = q.m3(p);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r1")->value.ToUint64(), 10u);
  EXPECT_EQ(f.ctx.FindVariable("r2")->value.ToUint64(), 1123u);
  EXPECT_EQ(f.ctx.FindVariable("r3")->value.ToUint64(), 10u);
  EXPECT_EQ(f.ctx.FindVariable("r4")->value.ToUint64(), 1123u);
  EXPECT_EQ(f.ctx.FindVariable("r5")->value.ToUint64(), 10u);
}

TEST(ObjectPropertySim, AFixedArrayOfQueuesPropertyHoldsEachQueue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int q1 [$] = '{1, 2};\n"
          "  int a [2][$] = '{'{6}, '{7, 8}};\n"
          "  class C;\n"
          "    int cy [2][$];\n"
          "    int ci [2][$] = '{'{4}, '{5, 6}};\n"
          "    int cd [2][];\n"
          "    int cx [2][3][$];\n"
          "    static int sy [2][$];\n"
          "    function void fill();\n"
          "      cy[0].push_back(7);\n"
          "      cx[1][2].push_back(8);\n"
          "    endfunction\n"
          "  endclass\n"
          "  C c, d;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    c.cy[1].push_back(9);\n"
          "    c.fill();\n"
          "    $display(\"%0d %0d %0d %0d\", c.cy[1][0], c.cy[1].size(),\n"
          "             c.cy[0][0], c.cx[1][2][0]);\n"
          "    $display(\"%0d %0d\", c.ci[1][1], c.ci[0].size());\n"
          "    c.cy[0] = q1;\n"
          "    c.cd[1] = q1;\n"
          "    $display(\"%0d %0d %0d\", c.cy[0][1], c.cy[0].size(), "
          "c.cd[1][0]);\n"
          "    d = new c;\n"
          "    d.cy[0].push_back(3);\n"
          "    $display(\"%0d %0d\", c.cy[0].size(), d.cy[0].size());\n"
          "    c.cy = '{'{3}, '{4, 5}};\n"
          "    $display(\"%0d %0d\", c.cy[1][1], c.cy[0].size());\n"
          "    c.cy = {q1, a[1]};\n"
          "    $display(\"%0d %0d\", c.cy[1][1], c.cy[0][0]);\n"
          "    a = c.ci;\n"
          "    c.cy = d.cy;\n"
          "    $display(\"%0d %0d %0d %0d\", a[1][1], a[0].size(), "
          "c.cy[0][2],\n"
          "             c.cy[1][0]);\n"
          "    C::sy[1].push_back(6);\n"
          "    $display(\"%0d %0d\", C::sy[1][0], c.sy[1].size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "9 1 7 8\n6 1\n2 2 1\n2 3\n5 1\n8 1\n6 1 3 9\n6 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim,
     ABelowRangeOrUnknownIndexIntoAnArrayOfQueuesPropertyReadsEmpty) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  class C; int q[1:2][$]; endclass\n"
                       "  C c = new;\n"
                       "  logic [1:0] k;\n"
                       "  initial begin\n"
                       "    c.q[1].push_back(5);\n"
                       "    $display(\"%0d %0d %0d\", c.q[0].size(), "
                       "c.q[1].size(), c.q[k].size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 1 0\n");
}

TEST(ObjectPropertySim, ARowOfATwoLevelArrayOfQueuesPropertyIsWrittenWhole) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  class C; int x[2][3][$]; endclass\n"
                       "  C c = new;\n"
                       "  initial begin\n"
                       "    c.x = '{'{'{1}, '{2, 3}, {}}, "
                       "'{'{4}, {}, '{5, 6, 7}}};\n"
                       "    c.x[1] = '{'{8}, '{9, 10}, {}};\n"
                       "    $display(\"%0d %0d %0d %0d\", c.x[0][1].size(), "
                       "c.x[0][1][1], c.x[1][1].size(), c.x[1][2].size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 3 2 0\n");
}

TEST(ObjectPropertySim, RowsOfATwoLevelArrayOfQueuesPropertyAreConcatenated) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  class C; int x[2][3][$]; endclass\n"
                       "  C c = new;\n"
                       "  int qq[$][$];\n"
                       "  initial begin\n"
                       "    c.x[0][1].push_back(4);\n"
                       "    c.x[1][2].push_back(7);\n"
                       "    qq = {c.x[0], c.x[1]};\n"
                       "    $display(\"%0d %0d %0d %0d\", qq.size(), qq[1][0], "
                       "qq[5][0], qq[2].size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "6 4 7 0\n");
}

TEST(ObjectPropertySim, AFixedArrayOfQueuesPropertyIsIteratedAndPrinted) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int cy [2][$] = '{'{3}, '{4, 5}};\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    foreach (c.cy[i, j])\n"
                       "      $display(\"%0d %0d %0d\", i, j, c.cy[i][j]);\n"
                       "    $display(\"%p\", c.cy);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0 3\n1 0 4\n1 1 5\n'{'{3}, '{4, 5}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, AFixedArrayOfQueuesPropertyIsReachedByItsBareName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    int cy [2][$];\n"
                 "    int dy [2][$];\n"
                 "    function void m();\n"
                 "      cy = '{'{7}, '{8, 9}};\n"
                 "      dy = cy;\n"
                 "      dy[0].push_back(5);\n"
                 "      $display(\"%0d %0d %0d\", dy[0][1], cy[0].size(),\n"
                 "               dy[1][1]);\n"
                 "    endfunction\n"
                 "    function int sum();\n"
                 "      int s = 0;\n"
                 "      foreach (cy[i, j]) s += cy[i][j] * (i + 1);\n"
                 "      return s;\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  C c;\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    c.m();\n"
                 "    $display(\"%0d\", c.sum());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5 1 9\n41\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim, EachShapeOfAFixedArrayOfQueuesPropertyHoldsItsQueues) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int qq [$][$] = '{'{1, 2}, '{3}, '{4}};\n"
          "  int q [$];\n"
          "  class C;\n"
          "    int cy [2][$] = '{'{1}, '{2, 3}};\n"
          "    int cz [2][$][$];\n"
          "    int cw [1:0][$];\n"
          "    int cv [2][$][2];\n"
          "    static int sy [2][$] = '{'{4}, '{5, 6}};\n"
          "  endclass\n"
          "  C c, d;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    q = {c.cy[1], 4};\n"
          "    $display(\"%0d %0d %0d %p\", q[2], q.size(), c.cy[1].sum(),\n"
          "             c.cy[1]);\n"
          "    c.cy[1][0] = 8;\n"
          "    c.cy[1].insert(0, 7);\n"
          "    $display(\"%0d %0d %0d\", c.cy[1][0], c.cy[1][1], "
          "c.cy[1].size());\n"
          "    c.cy[0] = c.cy[1];\n"
          "    c.cy[1].delete();\n"
          "    $display(\"%0d %0d\", c.cy[0][2], c.cy[1].size());\n"
          "    c.cy = qq[0:1];\n"
          "    $display(\"%0d %0d\", c.cy[0][1], c.cy[1][0]);\n"
          "    c.cy[0:1] = '{'{6}, '{6, 6}};\n"
          "    c.cy[5].push_back(1);\n"
          "    $display(\"%0d %0d %0d\", c.cy[0][0], c.cy[1].size(),\n"
          "             c.cy[5].size());\n"
          "    c.cz[1] = '{'{4, 5}};\n"
          "    d = new c;\n"
          "    d.cz[1][0].push_back(6);\n"
          "    $display(\"%0d %0d %0d\", d.cz[1][0][1], d.cz[1][0].size(),\n"
          "             c.cz[1][0].size());\n"
          "    c.cw = '{'{1}, '{2, 3}};\n"
          "    $display(\"%0d %0d %p\", c.cw[1][0], c.cw[0].size(), c.cw);\n"
          "    foreach (c.cw[i, j]) $display(\"%0d %0d %0d\", i, j, "
          "c.cw[i][j]);\n"
          "    c.cv[0] = '{'{1, 2}, '{3, 4}};\n"
          "    $display(\"%0d %0d %p\", c.cv[0][1][0], c.cv[0].size(), c.cv);\n"
          "    $display(\"%0d %0d %p\", C::sy[1][1], c.sy[0].size(), C::sy);\n"
          "  end\n"
          "endmodule\n",
          f),
      "4 3 5 '{2, 3}\n7 8 3\n3 0\n2 3\n6 2 0\n5 3 2\n"
      "1 2 '{'{1}, '{2, 3}}\n1 0 1\n0 0 2\n0 1 3\n"
      "3 2 '{'{'{1, 2}, '{3, 4}}, '{}}\n6 1 '{'{4}, '{5, 6}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ObjectPropertySim,
     AQueueOfTheWrongSizeLeavesAFixedArrayOfQueuesPropertyAndIsReported) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int qq [$][$] = '{'{1, 2}, '{3}, '{4}};\n"
                 "  class C;\n"
                 "    int cy [2][$] = '{'{7}, '{8, 9}};\n"
                 "  endclass\n"
                 "  C c;\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    c.cy = qq;\n"
                 "    $display(\"%0d %0d\", c.cy[0][0], c.cy[1].size());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "7 2\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 9, "7.6"));
}

TEST(ObjectPropertySim, APropertyArrayTakesItsTypedefsDimensionsAfterItsOwn) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int a_t [2];\n"
          "  typedef a_t b_t;\n"
          "  class K;\n"
          "    int x [2][$][3][4];\n"
          "    a_t f [3];\n"
          "    int g [$:1][2];\n"
          "    b_t f2;\n"
          "  endclass\n"
          "  K k;\n"
          "  initial begin\n"
          "    k = new;\n"
          "    k.x[1].push_back('{'{1, 2, 3, 4}, '{5, 6, 7, 8}, "
          "'{9, 10, 11, 12}});\n"
          "    $display(\"%0d %0d %0d\", k.x[1].size(), k.x[1][0][1][2], "
          "k.x[1][0][2][3]);\n"
          "    k.f[2][1] = 5; k.f[0] = '{3, 4};\n"
          "    $display(\"%0d %0d %0d\", k.f[2][1], k.f[0][1], k.f[1][0]);\n"
          "    k.g.push_back('{1, 2}); k.g.push_back('{3, 4});\n"
          "    k.g.push_back('{5, 6});\n"
          "    $display(\"%0d %0d\", k.g.size(), k.g[1][0]);\n"
          "    k.f2[1] = 3; k.f2[0] = 2;\n"
          "    $display(\"%0d %0d %p\", k.f2[1], k.f2[0], k.f2);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 7 12\n5 4 0\n2 3\n3 2 '{2, 3}\n");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "bounded queue overflow in push_back", 18,
                              "7.10.5"));
}

TEST(ObjectPropertySim, APropertyOfAnArrayTypedefHoldsElementsOfItsType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef bit [3:0] R2 [1:3];\n"
                       "  typedef byte B2 [2];\n"
                       "  typedef B2 B3;\n"
                       "  class K;\n"
                       "    R2 f;\n"
                       "    B3 g;\n"
                       "  endclass\n"
                       "  K k;\n"
                       "  initial begin\n"
                       "    k = new;\n"
                       "    k.f[1] = 4'hF; k.g[0] = 8'hFF; k.g[1] = 8'h7F;\n"
                       "    k.f[1] = k.f[1] + 1; k.g[0] = k.g[0] + 1;\n"
                       "    k.g[1] = k.g[1] + 1;\n"
                       "    $display(\"%0d %0d %0d %h\", k.f[1], k.g[0], "
                       "k.g[1], k.f[1] - 4'd1);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0 -128 f\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ObjectPropertySim,
     APastTheEndOrUnknownIndexIntoAnArrayOfQueuesPropertyReadsEmpty) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int cy [2][$];\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  integer i, k;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    c.cy[0].push_back(4);\n"
                       "    c.cy[1].push_back(6);\n"
                       "    i = 'x;\n"
                       "    k = 2;\n"
                       "    $display(\"%0d %0d %0d %0d\", c.cy[i].size(), "
                       "c.cy[k].size(),\n"
                       "             c.cy[0].size(), c.cy[1][0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0 1 6\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
