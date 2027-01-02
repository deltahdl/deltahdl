#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(DottedNameSimulation, StructMemberSelectReadsField) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] x; logic [7:0] y; } pair_t;\n"
      "  pair_t s;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    s = 16'hAB_CD;\n"
      "    result = s.x;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 0xABu);
}

TEST(DottedNameSimulation, StructMemberSelectWritesField) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] hi; logic [7:0] lo; } pair_t;\n"
      "  pair_t s;\n"
      "  initial begin\n"
      "    s = 16'h0000;\n"
      "    s.hi = 8'hFF;\n"
      "  end\n"
      "endmodule\n",
      f, "s");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 0xFF00u);
}

TEST(DottedNameSimulation, UnionMemberSelectReadsField) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module t;\n"
      "  typedef union packed { logic [7:0] a; logic [7:0] b; } u_t;\n"
      "  u_t u;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    u.a = 8'h42;\n"
      "    result = u.b;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 0x42u);
}

TEST(DottedNameSimulation, ClassMemberSelectReadsProperty) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module t;\n"
      "  class C;\n"
      "    int val;\n"
      "    function new;\n"
      "      val = 99;\n"
      "    endfunction\n"
      "  endclass\n"
      "  int result;\n"
      "  initial begin\n"
      "    C obj;\n"
      "    obj = new;\n"
      "    result = obj.val;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 99u);
}

TEST(DottedNameSimulation, NestedStructMemberSelectReadsDeepField) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] x; } inner_t;\n"
      "  typedef struct packed { inner_t sub; } outer_t;\n"
      "  outer_t o;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    o.sub.x = 8'h77;\n"
      "    result = o.sub.x;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 0x77u);
}

TEST(DottedNameSimulation, InstanceScopeReadsHierarchicalName) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module child;\n"
      "  logic [7:0] val;\n"
      "  initial val = 8'd42;\n"
      "endmodule\n"
      "module t;\n"
      "  child c1();\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    #1;\n"
      "    result = c1.val;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 42u);
}

TEST(DottedNameSimulation, InstanceScopeWritesHierarchicalName) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module child;\n"
      "  logic [7:0] val;\n"
      "endmodule\n"
      "module t;\n"
      "  child c1();\n"
      "  initial c1.val = 8'd55;\n"
      "endmodule\n",
      f, "c1.val");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 55u);
}

TEST(DottedNameSimulation, MemberSelectAndHierarchicalNameInSameModule) {
  SimFixture f;
  auto* v1 = RunAndFindVar(
      "module child;\n"
      "  logic [7:0] sig;\n"
      "  initial sig = 8'd10;\n"
      "endmodule\n"
      "module t;\n"
      "  child c1();\n"
      "  typedef struct packed { logic [7:0] x; logic [7:0] y; } pair_t;\n"
      "  pair_t s;\n"
      "  logic [7:0] r1, r2;\n"
      "  initial begin\n"
      "    s = 16'h00_33;\n"
      "    r1 = s.y;\n"
      "    #1;\n"
      "    r2 = c1.sig;\n"
      "  end\n"
      "endmodule\n",
      f, "r1");
  ASSERT_NE(v1, nullptr);
  EXPECT_EQ(v1->value.ToUint64(), 0x33u);
  auto* v2 = f.ctx.FindVariable("r2");
  ASSERT_NE(v2, nullptr);
  EXPECT_EQ(v2->value.ToUint64(), 10u);
}

TEST(DottedNameSimulation,
     InterfaceInstanceScopeReadsAndWritesHierarchicalName) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "interface simple_if;\n"
      "  logic [7:0] data;\n"
      "endinterface\n"
      "module t;\n"
      "  simple_if intf();\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    intf.data = 8'h5A;\n"
      "    result = intf.data;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 0x5Au);
}

TEST(DottedNameResolution, DottedNameWritesAnImportedFunctionsStaticLocal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  function int f();\n"
                       "    static int x = 0;\n"
                       "    return x;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module top;\n"
                       "  import p::*;\n"
                       "  initial begin\n"
                       "    f.x = 3;\n"
                       "    #1 $display(\"%0d %0d\", p::f(), f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 3\n");
}

TEST(DottedNameResolution, DottedNameReadsTheStaticLocalTheCallsKeep) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  function int f();\n"
                       "    static int x = 0;\n"
                       "    x = x + 1;\n"
                       "    return x;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module top;\n"
                       "  import p::*;\n"
                       "  function int g();\n"
                       "    static int y = 10;\n"
                       "    y = y + 5;\n"
                       "    return y;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d\", p::f(), f(), p::f.x);\n"
                       "    g.y = 1;\n"
                       "    $display(\"%0d %0d\", g(), g.y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2 2\n6 6\n");
}

TEST(DottedNameResolution, DottedNameWritesAStaticLocalNoCallHasMade) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  function int f();\n"
                       "    static int x;\n"
                       "    return x;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module top;\n"
                       "  import p::*;\n"
                       "  initial begin\n"
                       "    f.x = 4;\n"
                       "    #1 $display(\"%0d\", f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4\n");
}

TEST(DottedNameSimulation, NameThroughAStaticFunctionReachesItsLocal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  function int f();\n"
                       "    int x;\n"
                       "    x = x + 1;\n"
                       "    return x;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module m;\n"
                       "  import p::*;\n"
                       "  function int mc();\n"
                       "    automatic int t;\n"
                       "    parameter int K = 1;\n"
                       "    int c;\n"
                       "    t = K;\n"
                       "    c = c + t;\n"
                       "    return c;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    f.x = 3;\n"
                       "    $display(\"%0d %0d\", f.x, p::f.x);\n"
                       "    void'(f());\n"
                       "    $display(\"%0d %0d\", p::f(), p::f.x);\n"
                       "    void'(mc());\n"
                       "    $display(\"%0d %0d\", mc(), mc.c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 3\n5 5\n2 2\n");
}

TEST(DottedNameResolution, DottedNameBeforeAnInstanceWritesTheImportedStruct) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  struct { int x; } s2;\n"
                       "endpackage\n"
                       "module some_module;\n"
                       "  int x;\n"
                       "endmodule\n"
                       "module m;\n"
                       "  import p::*;\n"
                       "  if (1) begin : s1\n"
                       "    initial begin\n"
                       "      s2.x = 2;\n"
                       "      #1 $display(\"%0d %0d\", p::s2.x, s1.s2.x);\n"
                       "    end\n"
                       "    some_module s2();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DottedNameResolution, NestedReadBeforeAnInstanceReadsTheImportedStruct) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  struct { int x; } s2;\n"
                       "endpackage\n"
                       "module some_module;\n"
                       "  int x = 3;\n"
                       "endmodule\n"
                       "module m;\n"
                       "  import p::*;\n"
                       "  initial p::s2.x = 7;\n"
                       "  if (1) begin : o\n"
                       "    if (1) begin : i\n"
                       "      initial #1 $display(\"%0d\", s2.x);\n"
                       "    end\n"
                       "    some_module s2();\n"
                       "  end\n"
                       "  if (1) begin : a\n"
                       "    some_module s2();\n"
                       "    initial #2 $display(\"%0d\", s2.x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7\n3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DottedNameResolution, AnInstanceDeclaredAfterItsUseIsAHierarchicalName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n  int sig = 4;\nendmodule\n"
                       "module t;\n  int r;\n"
                       "  initial #1 begin\n    r = c1.sig;\n"
                       "    $display(\"%0d\", r);\n  end\n"
                       "  child c1();\nendmodule\n",
                       f),
            "4\n");
}

TEST(DottedNameResolution, AnotherTopModulesNameIsAHierarchicalName) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops("module other;\n  int sig = 8;\nendmodule\n"
                              "module top;\n"
                              "  initial #1 $display(\"%0d\", other.sig);\n"
                              "endmodule\n",
                              f),
            "8\n");
}

TEST(DottedNameResolution, DISABLED_APackageSubroutinesStructMemberSelect) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n  typedef struct { int a; } st;\n"
                       "  function int g();\n    st s;\n    s.a = 6;\n"
                       "    return s.a;\n  endfunction\nendpackage\n"
                       "module t;\n  initial $display(\"%0d\", p::g());\n"
                       "endmodule\n",
                       f),
            "6\n");
}

TEST(DottedNameResolution, AProgramsStructMemberSelect) {
  SimFixture f;
  EXPECT_EQ(RunCapture("program t;\n  typedef struct { int a; } st;\n"
                       "  st s;\n  initial begin\n    s.a = 7;\n"
                       "    $display(\"%0d\", s.a);\n  end\nendprogram\n"
                       "module tb; t u(); endmodule\n",
                       f),
            "7\n");
}

TEST(DottedNameResolution, AnExplicitlyImportedFunctionHeadsItsStaticLocal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n  function void f();\n"
                       "    static int x;\n    x = 5;\n  endfunction\n"
                       "endpackage\n"
                       "module t;\n  import p::f;\n"
                       "  initial begin\n    f();\n"
                       "    $display(\"%0d\", f.x);\n  end\nendmodule\n",
                       f),
            "5\n");
}

TEST(DottedNameResolution, AGenerateBlockShadowsAWildcardImportedStruct) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n  struct { int x; } s1;\nendpackage\n"
                       "module t;\n  import p::*;\n"
                       "  if (1) begin : s1\n    int x;\n"
                       "    initial begin\n      s1.x = 1;\n"
                       "      #1 $display(\"%0d %0d\", x, p::s1.x);\n"
                       "    end\n  end\nendmodule\n",
                       f),
            "1 0\n");
}

TEST(DottedNameResolution, TheSecondStaticLocalOfAFunctionIsReached) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  function int f();\n"
                       "    static int a = 3;\n"
                       "    static int b = 5;\n"
                       "    return a + b;\n"
                       "  endfunction\n"
                       "  initial $display(\"%0d\", f.b);\n"
                       "endmodule\n",
                       f),
            "5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DottedNameResolution, ALocalOfAnUnnamedBlockIsReachedByNoDottedName) {
  SimFixture f;
  RunCapture(
      "module top;\n"
      "  function int f1(); begin static int x = 1; return x; end\n"
      "  endfunction\n"
      "  function int f2(); while (1) begin static int x = 2; return x; end\n"
      "  endfunction\n"
      "  function int f3(); if (1) begin static int x = 3; return x; end\n"
      "  endfunction\n"
      "  function automatic int g(); int p; p = 4; return p; endfunction\n"
      "  initial begin\n"
      "    $display(\"%0d\", f1.x);\n"
      "    $display(\"%0d\", f2.x);\n"
      "    $display(\"%0d\", f3.x);\n"
      "    $display(\"%0d\", g.p);\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "hierarchical name reaches variable 'x' declared in an "
                 "unnamed block",
                 {10, 11, 12}, "6.21");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "hierarchical name reaches automatic variable 'p'", {13},
                 "6.21");
}

TEST(MissingMemberOutsideProcedures, TheMembersOfItemsHaveTheirValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module sub(input logic i, output logic o);
  assign o = i;
endmodule
module t;
  typedef struct packed {logic hi, lo;} two;
  two x, y;
  wire two z;
  wire a, g;
  assign x.hi = 1;
  assign a = x.hi;
  wire d = x.hi;
  sub v(.i(x.hi), .o(y.lo));
  buf k(g, x.hi);
  buf l(z.lo, x.hi);
  initial #1 $display("%b %b %b %b %b", a, d, y.lo, g, z.lo);
endmodule
)",
                       f),
            "1 1 1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberBehindAPath, EachDeclaredOneIsReached) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic [1:0] a; logic b; } two;
typedef struct { two s; two v[2]; } outer;
module low;
  uwire two w;
  two x;
  outer y;
  if (1) begin : g
    two z;
  end
endmodule
module mid;
  low l();
endmodule
module t;
  low m();
  mid n();
  logic c;
  assign m.w.b = 1;
  initial begin
    m.x.b = 1;
    n.l.x.b = 1;
    t.n.l.x.b = 1;
    m.g.z.b = 1;
    m.y.s.b = 1;
    c = m.x.b;
    #1 $display("%b %b %b %b %b %b", m.w.b, m.x.b, n.l.x.b, m.g.z.b, m.y.s.b, c);
  end
endmodule
)",
                       f),
            "1 1 1 1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberBehindAPath, OneOfAnElementIsReadAndWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic [1:0] a; logic b; } two;
typedef struct { two s; two v[2]; } outer;
module low;
  outer y;
  if (1) begin : g
    outer z;
  end
endmodule
module mid;
  low l();
endmodule
module t;
  low m();
  mid n();
  initial begin
    m.y.v[1].b = 1;
    m.y.v[0].b = 0;
    n.l.y.v[0].b = 1;
    n.l.y.v[1].b = 0;
    m.g.z.v[1].b = 1;
    m.g.z.v[0].b = 0;
    $write("%b %b ", m.y.v[1].b, m.y.v[0].b);
    $write("%b %b ", n.l.y.v[0].b, n.l.y.v[1].b);
    $display("%b %b", m.g.z.v[1].b, m.g.z.v[0].b);
  end
endmodule
)",
                       f),
            "1 0 1 0 1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DriversOfAPartOfANet, MeetInABitBelowAPackedElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module one(output logic o);
  assign o = 1;
endmodule
module nil(output logic o);
  assign o = 0;
endmodule
module t;
  wire [1:0][3:0] a, b, c, d;
  wire [0:1][3:0] r;
  wire [1:0][3:0] e [1:0];
  assign a[1][0] = 1, a[1][0] = 0;
  assign b[1][2:1] = 2'b11, b[1][2:1] = 2'b00;
  buf g1(c[0][3], 1'b1);
  buf g0(c[0][3], 1'b0);
  one p1(d[1][1]);
  nil p0(d[1][1]);
  assign r[1][0] = 1, r[1][0] = 0;
  assign e[1][0][2] = 1, e[1][0][2] = 0;
  initial #1 $display("%b %b %b %b %b %b %b", a, b, c, d, r, e[1], e[0]);
endmodule
)",
                       f),
            "zzzxzzzz zxxzzzzz zzzzxzzz zzxzzzzz "
            "zzzzzzzx zzzzzxzz zzzzzzzz\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DriversOfAPartOfANet, MeetInAnElementBehindAPath) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module one(output logic o);
  assign o = 1;
endmodule
module nil(output logic o);
  assign o = 0;
endmodule
module low;
  wire w [1:0];
  wire [1:0] v [1:0];
endmodule
module t;
  low m(), n();
  assign m.w[1] = 1;
  assign m.w[0] = 1, m.w[0] = 0;
  assign m.v[1] = 2'b01;
  assign m.v[0][1] = 1, m.v[0][1] = 0;
  buf g1(n.w[1], 1'b1);
  buf g0(n.w[1], 1'b0);
  one p(n.w[0]);
  one p1(n.v[1][0]);
  nil p0(n.v[1][0]);
  buf g(n.v[0][1], 1'b1);
  initial begin
    #1 $write("%b%b %b %b ", m.w[1], m.w[0], m.v[1], m.v[0]);
    $display("%b%b %b %b", n.w[1], n.w[0], n.v[1], n.v[0]);
  end
endmodule
)",
                       f),
            "1x 01 xz x1 zx 1z\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DriversOfAPartOfANet, MeetThoseOfAUserDefinedPrimitive) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(primitive inv(output o, input i);
  table
    0 : 1;
    1 : 0;
  endtable
endprimitive
module low;
  wire w [1:0];
  wire [1:0] v [1:0];
  wire [1:0][1:0] q;
endmodule
module t;
  low m();
  wire w [1:0];
  wire [1:0] v [1:0];
  wire [1:0][1:0] q;
  logic a = 0, b = 1;
  inv u1(w[1], a), u2(w[0], a), u3(w[0], b);
  inv u4(v[1][0], a), u5(v[1][0], b);
  inv u6(q[1][0], a), u7(q[1][0], b);
  inv m1(m.w[1], a), m2(m.w[0], a), m3(m.w[0], b);
  inv m4(m.v[1][0], a), m5(m.v[1][0], b);
  inv m6(m.q[0][1], a), m7(m.q[0][1], b);
  task show;
    $write("%b%b %b %b ", w[1], w[0], v[1], q);
    $display("%b%b %b %b", m.w[1], m.w[0], m.v[1], m.q);
  endtask
  initial begin
    #1 show;
    a = 1;
    #1 show;
  end
endmodule
)",
                       f),
            "1x zx zxzz 1x zx zzxz\n"
            "00 z0 z0zz 00 z0 zz0z\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberBehindAPath, ALaterTypeOfTheNameIsNotItsStructures) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic [3:0] a, b; } S;
typedef struct packed { S s; } outer;
module low;
  S s = 8'hab;
  outer o = 8'h12;
  typedef struct packed { logic [3:0] c, d; } S;
  S own = 8'hcd;
endmodule
module t;
  low m();
  initial #1 $display("%h %h %h %h", m.s.a, m.s.b, m.o.s.a, m.o.s.b);
endmodule
)",
                       f),
            "a b 1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DriversOfAPartOfANet, MeetInAnArrayOfPackedNets) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(primitive inv(output o, input i);
  table
    0 : 1;
    1 : 0;
  endtable
endprimitive
module one(output logic o);
  assign o = 1;
endmodule
module nil(output logic o);
  assign o = 0;
endmodule
module t;
  wire [1:0][3:0] e [1:0];
  wire [1:0][3:0] f [1:0];
  logic a = 0, b = 1;
  assign e[0][1][2:1] = 2'b11, e[0][1][2:1] = 2'b00;
  buf g1(e[1][0][3], 1'b1);
  buf g0(e[1][0][3], 1'b0);
  one p1(f[1][1][1]);
  nil p0(f[1][1][1]);
  inv u1(f[0][0][2], a), u0(f[0][0][2], b);
  initial #1 $display("%b %b %b %b", e[0], e[1], f[1], f[0]);
endmodule
)",
                       f),
            "zxxzzzzz zzzzxzzz zzxzzzzz zzzzzxzz\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DriversOfAPartOfANet, APrimitiveOutsideTheNetDrivesNothing) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(primitive inv(output o, input i);
  table
    0 : 1;
    1 : 0;
  endtable
endprimitive
module t;
  wire w [1:0];
  wire [1:0] p;
  logic a = 0;
  inv u(w[1], a);
  inv v(p[0], a);
  assign p[2] = 1;
  inv x(p[3], a);
  initial #1 $display("%b%b %b", w[1], w[0], p);
endmodule
)",
                       f),
            "1z z1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
