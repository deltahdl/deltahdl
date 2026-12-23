#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(SuperSimulation, SuperPropertyReturnsBaseValue) {
  EXPECT_EQ(RunAndGet("class Packet;\n"
                      "  int value;\n"
                      "  function new(); value = 10; endfunction\n"
                      "endclass\n"
                      "class LinkedPacket extends Packet;\n"
                      "  int value;\n"
                      "  function new(); super.new(); value = 20; endfunction\n"
                      "  function int get_base_value();\n"
                      "    return super.value;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    static LinkedPacket lp = new;\n"
                      "    result = lp.get_base_value();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            10u);
}

TEST(SuperSimulation, SuperMethodCallDispatchesToBase) {
  EXPECT_EQ(RunAndGet("class Packet;\n"
                      "  int value;\n"
                      "  function new(); value = 3; endfunction\n"
                      "  function int delay();\n"
                      "    return value * value;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class LinkedPacket extends Packet;\n"
                      "  int value;\n"
                      "  function new(); super.new(); value = 5; endfunction\n"
                      "  function int delay();\n"
                      "    return super.delay() + value * super.value;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    static LinkedPacket lp = new;\n"
                      "    result = lp.delay();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            24u);
}

TEST(SuperSimulation, SuperAccessesInheritedMember) {
  EXPECT_EQ(RunAndGet("class Base;\n"
                      "  int x;\n"
                      "  function new(); x = 99; endfunction\n"
                      "endclass\n"
                      "class Derived extends Base;\n"
                      "  function new(); super.new(); endfunction\n"
                      "  function int get();\n"
                      "    return super.x;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    static Derived d = new;\n"
                      "    result = d.get();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            99u);
}

TEST(SuperSimulation, SuperPropertyWriteUpdatesBase) {
  EXPECT_EQ(RunAndGet("class Base;\n"
                      "  int x;\n"
                      "  function new(); x = 1; endfunction\n"
                      "endclass\n"
                      "class Derived extends Base;\n"
                      "  int x;\n"
                      "  function new(); super.new(); x = 2; endfunction\n"
                      "  function void set_base(int v);\n"
                      "    super.x = v;\n"
                      "  endfunction\n"
                      "  function int get_base();\n"
                      "    return super.x;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    static Derived d = new;\n"
                      "    d.set_base(55);\n"
                      "    result = d.get_base();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            55u);
}

TEST(SuperSimulation, SuperReachesInheritedGrandparentMember) {
  EXPECT_EQ(RunAndGet("class A;\n"
                      "  int x;\n"
                      "  function new(); x = 10; endfunction\n"
                      "endclass\n"
                      "class B extends A;\n"
                      "  function new(); super.new(); endfunction\n"
                      "endclass\n"
                      "class C extends B;\n"
                      "  function new(); super.new(); endfunction\n"
                      "  function int get();\n"
                      "    return super.x;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    static C c = new;\n"
                      "    result = c.get();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            10u);
}

TEST(SuperSimulation, SuperInitializationOrder) {
  EXPECT_EQ(RunAndGet("class Base;\n"
                      "  int x;\n"
                      "  function new(); x = 5; endfunction\n"
                      "endclass\n"
                      "class Derived extends Base;\n"
                      "  int y;\n"
                      "  function new();\n"
                      "    super.new();\n"
                      "    y = super.x + 1;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    static Derived d = new;\n"
                      "    result = d.y;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            6u);
}

TEST(SuperSimulation, ImplicitSuperNewInitializesBase) {
  EXPECT_EQ(RunAndGet("class Base;\n"
                      "  int x;\n"
                      "  function new(); x = 7; endfunction\n"
                      "endclass\n"
                      "class Derived extends Base;\n"
                      "  int y;\n"
                      "  function new(); y = 2; endfunction\n"
                      "  function int get_base();\n"
                      "    return super.x;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    static Derived d = new;\n"
                      "    result = d.get_base();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            7u);
}

TEST(SuperSim, BaseConstructorWriteReadThroughHandleFromAnotherClass) {
  EXPECT_EQ(RunAndGet("class InnerBase;\n"
                      "  int v;\n"
                      "  function new(int a);\n"
                      "    v = a;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class Inner extends InnerBase;\n"
                      "  int k;\n"
                      "  function new();\n"
                      "    super.new(3);\n"
                      "    k = 9;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class Plain;\n"
                      "  Inner child;\n"
                      "  int seen;\n"
                      "  function new();\n"
                      "    child = new;\n"
                      "    seen = child.v * 10 + child.k;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    Plain p;\n"
                      "    p = new;\n"
                      "    result = p.seen * 100 + p.child.v;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            3903u);
}

TEST(SuperSim, BaseWriteLeavesAShadowingDerivedPropertyAlone) {
  EXPECT_EQ(RunAndGet("class Base;\n"
                      "  int v;\n"
                      "  function new(int a);\n"
                      "    v = a;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class Der extends Base;\n"
                      "  int v = 7;\n"
                      "  function new();\n"
                      "    super.new(3);\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    Der d;\n"
                      "    d = new;\n"
                      "    result = d.v;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            7u);
}

TEST(SuperSimulation, SuperNamesAnInheritedAssociativeProperty) {
  auto v = RunAndGet(
      "module t;\n"
      "  class Base;\n"
      "    int m[string];\n"
      "  endclass\n"
      "  class Sub extends Base;\n"
      "    function void fill(); m[\"a\"] = 9; super.m[\"b\"] = 4; "
      "endfunction\n"
      "    function int show(); return super.m.num() * 100 + super.m[\"a\"] * "
      "10\n"
      "      + m[\"b\"]; endfunction\n"
      "  endclass\n"
      "  Sub s;\n"
      "  int result;\n"
      "  initial begin\n"
      "    s = new; s.fill();\n"
      "    result = s.show();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 294u);
}

TEST(SuperSimulation, SuperReachesAHiddenBaseAssociativeProperty) {
  auto v = RunAndGet(
      "module t;\n"
      "  class Base;\n"
      "    int m[string];\n"
      "    function int base_num(); return m.num(); endfunction\n"
      "  endclass\n"
      "  class Sub extends Base;\n"
      "    int m[string];\n"
      "    function void fill(); m[\"a\"] = 9; super.m[\"b\"] = 1;\n"
      "      super.m[\"c\"] = 2; endfunction\n"
      "    function int show(); return super.m.num() * 100 + m.num() * 10\n"
      "      + super.m[\"c\"]; endfunction\n"
      "  endclass\n"
      "  Sub s;\n"
      "  int result;\n"
      "  initial begin\n"
      "    s = new; s.fill();\n"
      "    result = s.show() * 10 + s.base_num();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 2122u);
}

TEST(SuperSim, VirtualInterfaceMemberReadThroughSuper) {
  auto v = RunAndGet(
      "interface SBus; int a; endinterface\n"
      "class Base; virtual SBus vif; endclass\n"
      "class Derived extends Base;\n"
      "  function int sv(); return super.vif.a; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  SBus s();\n"
      "  Derived d;\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = new; d.vif = s; s.a = 64;\n"
      "    result = d.sv();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 64u);
}

TEST(SuperSimulation, SuperReachesTheBaseMemberOfEveryKind) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class A;\n"
      "  int x = 1;\n"
      "  static int s = 30;\n"
      "  virtual function int vf(); return 100; endfunction\n"
      "  function int g(); return 7; endfunction\n"
      "  task tk(output int o); o = 11; endtask\n"
      "  static function int sf(); return 40; endfunction\n"
      "endclass\n"
      "class B extends A;\n"
      "  int x = 2;\n"
      "  static int s = 31;\n"
      "  virtual function int vf(); return 200 + super.vf(); endfunction\n"
      "  task tk(output int o); int t; super.tk(t); o = t + 1000; endtask\n"
      "  static function int sf(); return 41; endfunction\n"
      "endclass\n"
      "class C extends B;\n"
      "  int x = 3;\n"
      "  virtual function int vf(); return 300 + super.vf(); endfunction\n"
      "  function int bx(); return super.x; endfunction\n"
      "  function int bs(); return super.s; endfunction\n"
      "  function int bg(); return super.g(); endfunction\n"
      "  function int bsf(); return super.sf(); endfunction\n"
      "  task bt(output int o); super.tk(o); endtask\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2, r3, r4, r5, r6, r7;\n"
      "  initial begin\n"
      "    automatic C c = new;\n"
      "    automatic A a = c;\n"
      "    r1 = c.vf(); r2 = a.vf(); r3 = c.bx(); r4 = c.bs();\n"
      "    r5 = c.bg(); r6 = c.bsf(); c.bt(r7);\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 600u},
                    {"r2", 600u},
                    {"r3", 2u},
                    {"r4", 31u},
                    {"r5", 7u},
                    {"r6", 41u},
                    {"r7", 1011u}});
}

TEST(SuperSimulation, SuperStopsAtTheMemberOneLevelUp) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class A;\n"
      "  int x = 1;\n"
      "  function int g(); return 5; endfunction\n"
      "endclass\n"
      "class B extends A;\n"
      "  int x = 2;\n"
      "  function int g(); return 6; endfunction\n"
      "endclass\n"
      "class C extends B;\n"
      "  int x = 3;\n"
      "  function int g(); return 8; endfunction\n"
      "  function int bx(); return super.x * 10 + super.g(); endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int r1;\n"
      "  initial begin\n"
      "    automatic C c = new;\n"
      "    r1 = c.bx();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 26u}});
}

TEST(SuperSimulation, SuperReachesTheBaseMemberInEveryPlace) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package pk;\n"
      "  class P; int i = 1; function int get(); return 10; endfunction "
      "endclass\n"
      "  class L extends P; int i = 2; function int get(); "
      "return super.i + super.get(); endfunction endclass\n"
      "endpackage\n"
      "interface itf;\n"
      "  class IP; int i = 3; endclass\n"
      "  class IL extends IP; int i = 4; function int get(); "
      "return super.i; endfunction endclass\n"
      "  function automatic int t(); IL l = new; return l.get(); "
      "endfunction\n"
      "endinterface\n"
      "program pg(output int r);\n"
      "  class QP; int i = 5; endclass\n"
      "  class QL extends QP; int i = 6; function int get(); "
      "return super.i; endfunction endclass\n"
      "  initial begin automatic QL l = new; r = l.get(); end\n"
      "endprogram\n"
      "module t;\n"
      "  int r1, r2, r3, r4;\n"
      "  itf i();\n"
      "  pg p(r4);\n"
      "  if (1) begin : g\n"
      "    class GP; int i = 9; endclass\n"
      "    class GL extends GP; int i = 10; function int get(); "
      "return super.i; endfunction endclass\n"
      "    function automatic int t(); GL l = new; return l.get(); "
      "endfunction\n"
      "  end\n"
      "  initial begin\n"
      "    automatic pk::L l = new;\n"
      "    r1 = l.get(); r2 = i.t(); r3 = g.t();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 11u}, {"r2", 3u}, {"r3", 9u}, {"r4", 5u}});
}

TEST(SuperSimulation, DISABLED_SuperInANestedSiblingClassReachesTheBaseMember) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Out;\n"
      "  class NP; int i = 7; endclass\n"
      "  class NL extends NP; int i = 8; function int get(); "
      "return super.i; endfunction endclass\n"
      "  static function int t(); NL l = new; return l.get(); "
      "endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int r1;\n"
      "  initial r1 = Out::t();\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 7u}});
}

TEST(SuperSimulation, SuperReadsTheBaseValueAndLocalParameters) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class G #(int GG = 11); endclass\n"
      "class B #(int P = 3) extends G #(13);\n"
      "  localparam int L = P + 1;\n"
      "  parameter int Q = 7;\n"
      "endclass\n"
      "class D extends B #(5);\n"
      "  localparam int P = 9;\n"
      "  localparam int L = 0;\n"
      "  int r_tk, r_c1, r_c2;\n"
      "  function new(); super.new(); r_c1 = super.P; r_c2 = super.L; "
      "endfunction\n"
      "  function int sp(); return super.P * 100 + P; endfunction\n"
      "  function int sl(); return super.L * 100 + L; endfunction\n"
      "  function int sq(); return super.Q; endfunction\n"
      "  function int sg(); return super.GG; endfunction\n"
      "  task tk(); r_tk = super.P; endtask\n"
      "endclass\n"
      "class E extends B;\n"
      "  int r_c;\n"
      "  function new(); r_c = super.P * 2; endfunction\n"
      "  function int sp(); return super.P; endfunction\n"
      "endclass\n"
      "class F #(int N = 2) extends B #(N * 2);\n"
      "  function int sp(); return super.P; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11;\n"
      "  initial begin\n"
      "    automatic D d = new;\n"
      "    automatic E e = new;\n"
      "    automatic F f = new;\n"
      "    automatic F #(4) f4 = new;\n"
      "    d.tk();\n"
      "    r1 = d.sp(); r2 = d.sl(); r3 = d.sq(); r4 = d.sg();\n"
      "    r5 = d.r_tk; r6 = d.r_c1; r7 = d.r_c2; r8 = e.sp();\n"
      "    r9 = f.sp(); r10 = f4.sp(); r11 = e.r_c;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 509u},
                    {"r2", 600u},
                    {"r3", 7u},
                    {"r4", 13u},
                    {"r5", 5u},
                    {"r6", 5u},
                    {"r7", 6u},
                    {"r8", 3u},
                    {"r9", 4u},
                    {"r10", 8u},
                    {"r11", 6u}});
}

TEST(SuperSimulation, ImplicitSuperNewRunsTheBaseConstructorFirstAtEveryLevel) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class A;\n"
      "  static int log;\n"
      "  int x;\n"
      "  function new(); log = log * 10 + 4; x = 7; endfunction\n"
      "endclass\n"
      "class B extends A;\n"
      "endclass\n"
      "class C extends B;\n"
      "  function new(); log = log * 10 + 3; endfunction\n"
      "endclass\n"
      "class E extends A;\n"
      "  function new(); log = log * 10 + 9; endfunction\n"
      "endclass\n"
      "class F extends A;\n"
      "  int y = 2;\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2, r3, r4, r5;\n"
      "  initial begin\n"
      "    automatic C c;\n"
      "    automatic B b;\n"
      "    automatic E e;\n"
      "    automatic F f;\n"
      "    c = new; r1 = A::log; A::log = 0;\n"
      "    b = new; r2 = A::log; A::log = 0;\n"
      "    e = new; r3 = A::log;\n"
      "    f = new; r4 = f.x; r5 = e.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(
      f, design,
      {{"r1", 43u}, {"r2", 4u}, {"r3", 49u}, {"r4", 7u}, {"r5", 7u}});
}

TEST(SuperSimulation,
     DISABLED_ImplicitSuperNewCallsABaseConstructorWithDefaultArguments) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class A;\n"
      "  static int log;\n"
      "  function new(int k = 4); log = log * 10 + k; endfunction\n"
      "endclass\n"
      "class B extends A;\n"
      "endclass\n"
      "class C extends B;\n"
      "  function new(); log = log * 10 + 3; endfunction\n"
      "endclass\n"
      "class D extends A;\n"
      "  function new(); super.new(); log = log * 10 + 3; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2, r3;\n"
      "  initial begin\n"
      "    automatic B b;\n"
      "    automatic C c;\n"
      "    automatic D d;\n"
      "    b = new; r1 = A::log; A::log = 0;\n"
      "    c = new; r2 = A::log; A::log = 0;\n"
      "    d = new; r3 = A::log;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 4u}, {"r2", 43u}, {"r3", 43u}});
}

TEST(SuperSimulation, SuperReachesTheBaseEnumNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class P;\n"
                 "    typedef enum {A = 3, B = 8} e_t;\n"
                 "    int c = 7;\n"
                 "  endclass\n"
                 "  class D extends P;\n"
                 "    int A = 9;\n"
                 "    typedef enum {c = 5} d_t;\n"
                 "    function void show();\n"
                 "      $display(\"%0d %0d %0d\", super.A, super.B, super.c);\n"
                 "      $display(\"%0d %0d %0d\", this.A, this.B, this.c);\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  class E extends D;\n"
                 "    function int up();\n"
                 "      return super.B;\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  E e = new;\n"
                 "  initial begin\n"
                 "    e.show();\n"
                 "    $display(\"%0d\", e.up());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3 8 7\n9 8 5\n8\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(SuperSimulation, SuperReachesWhatTheBaseStructuresAndObjectsHold) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef struct packed { logic [3:0] f, g; } p_t;\n"
          "  typedef struct { int f; byte g; } u_t;\n"
          "  class N;\n"
          "    int x = 5;\n"
          "    N next;\n"
          "  endclass\n"
          "  class P;\n"
          "    N h;\n"
          "    N only;\n"
          "    p_t ps;\n"
          "    u_t us;\n"
          "    function new();\n"
          "      N n = new;\n"
          "      n.x = 8; h = new; h.next = n; only = new;\n"
          "      ps.f = 4'd2; ps.g = 4'd3; us.f = 40; us.g = 8'd41;\n"
          "    endfunction\n"
          "    function void base();\n"
          "      $display(\"%0d %0d %0d\", h.x, h.next.x, only.x);\n"
          "      $display(\"%0d %0d %0d %0d\", ps.f, ps.g, us.f, us.g);\n"
          "    endfunction\n"
          "  endclass\n"
          "  class D extends P;\n"
          "    int h = 9;\n"
          "    int ps = 10;\n"
          "    int us = 11;\n"
          "    function void show();\n"
          "      $display(\"%0d %0d %0d\", super.h.x, super.h.next.x, "
          "super.only.x);\n"
          "      $display(\"%0d %0d %0d %0d\", super.ps.f, super.ps.g, "
          "super.us.f,\n"
          "               super.us.g);\n"
          "    endfunction\n"
          "    function void put();\n"
          "      super.h.x = 6; super.h.next.x = 7; super.only.x = 12;\n"
          "      super.ps.g = 4'd9; super.us.f = 50;\n"
          "    endfunction\n"
          "    task put_in_a_task();\n"
          "      super.h.x = 16; super.h.next.x = 17; super.only.x = 22;\n"
          "      super.ps.f = 4'd13; super.us.g = 8'd60;\n"
          "    endtask\n"
          "    function void own();\n"
          "      $display(\"%0d %0d %0d\", this.h, this.ps, this.us);\n"
          "    endfunction\n"
          "  endclass\n"
          "  D d = new;\n"
          "  initial begin\n"
          "    d.show();\n"
          "    d.put(); d.base();\n"
          "    d.put_in_a_task(); d.base(); d.show(); d.own();\n"
          "  end\n"
          "endmodule\n",
          f),
      "5 8 5\n2 3 40 41\n6 7 12\n2 9 50 41\n16 17 22\n13 9 50 60\n16 17 22\n13 "
      "9 50 60\n9 10 11\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(SuperSimulation, SuperWritesTheBaseOfTheClassItsMethodIsIn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class A;\n"
                       "    int x = 1;\n"
                       "    static int s = 10;\n"
                       "    function int ax();\n"
                       "      return x;\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  class B extends A;\n"
                       "    int x = 2;\n"
                       "    static int s = 20;\n"
                       "    function new();\n"
                       "      super.x = 3;\n"
                       "    endfunction\n"
                       "    function void put();\n"
                       "      super.x = 5; super.s = 15;\n"
                       "    endfunction\n"
                       "    task add();\n"
                       "      super.x += 6;\n"
                       "      $display(\"%0d\", super.x);\n"
                       "      super.x <= 30;\n"
                       "      #1;\n"
                       "    endtask\n"
                       "    function int bx();\n"
                       "      return x;\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  class C extends B;\n"
                       "    int x = 4;\n"
                       "  endclass\n"
                       "  class E extends C;\n"
                       "    int x = 7;\n"
                       "    static int s = 40;\n"
                       "  endclass\n"
                       "  C c = new;\n"
                       "  E e = new;\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d\", c.ax(), c.bx(), c.x);\n"
                       "    c.put(); e.put();\n"
                       "    $display(\"%0d %0d %0d\", c.ax(), c.bx(), c.x);\n"
                       "    $display(\"%0d %0d %0d\", e.ax(), e.bx(), e.x);\n"
                       "    $display(\"%0d %0d %0d\", A::s, B::s, E::s);\n"
                       "    e.add();\n"
                       "    $display(\"%0d %0d %0d\", e.ax(), e.bx(), e.x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 2 4\n5 2 4\n5 2 7\n15 20 40\n11\n30 2 7\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(SuperSimulation, SuperReachesTheQueuesAndArraysOfTheBaseClass) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class N;\n"
          "    int x = 5;\n"
          "  endclass\n"
          "  class P;\n"
          "    int q[$];\n"
          "    int a[3];\n"
          "    int d[];\n"
          "    int m[2][2];\n"
          "    N h[2];\n"
          "    static int sq[$];\n"
          "    static int sa[2];\n"
          "    function new();\n"
          "      q.push_back(4); q.push_back(5);\n"
          "      a[0] = 6; a[1] = 7; a[2] = 8;\n"
          "      d = new[2]; d[1] = 9;\n"
          "      m[1][0] = 14;\n"
          "      h[1] = new;\n"
          "    endfunction\n"
          "    function void base();\n"
          "      $display(\"%0d %0d %0d %0d\", q.size(), q[0], q[1], q[2]);\n"
          "      $display(\"%0d %0d %0d %0d\", a[0], a[1], a[2], d[0]);\n"
          "      $display(\"%0d %0d\", m[0][1], h[1].x);\n"
          "    endfunction\n"
          "  endclass\n"
          "  class D extends P;\n"
          "    function void show();\n"
          "      $display(\"%0d %0d %0d\", super.q.size(), super.q[0], "
          "super.q[1]);\n"
          "      $display(\"%0d %0d %0d %0d\", super.a[0], super.a[2], "
          "super.d.size(),\n"
          "               super.d[1]);\n"
          "      $display(\"%0d %0d\", super.m[1][0], super.h[1].x);\n"
          "    endfunction\n"
          "    function void put();\n"
          "      super.q.push_back(3); super.q[0] = 40;\n"
          "      super.a[2] = 1; super.a[0] += 10;\n"
          "      super.d[0] = 11; super.m[0][1] = 15; super.h[1].x = 16;\n"
          "    endfunction\n"
          "    function void whole();\n"
          "      int b[3];\n"
          "      b = super.a;\n"
          "      super.a = '{b[2], b[1], b[0]};\n"
          "      super.d = new[3];\n"
          "      $display(\"%0d %0d %0d\", a[0], a[2], d.size());\n"
          "      b[0] = super.q.pop_front();\n"
          "      $display(\"%0d %0d\", b[0], q.size());\n"
          "      super.a.reverse(); super.q.delete();\n"
          "      $display(\"%0d %0d %0d\", a[0], a[2], q.size());\n"
          "    endfunction\n"
          "    function void shared();\n"
          "      super.sq.push_back(21); super.sa[1] = 22;\n"
          "      $display(\"%0d %0d %0d\", super.sq.size(), super.sq[0], "
          "super.sa[1]);\n"
          "    endfunction\n"
          "  endclass\n"
          "  D o = new;\n"
          "  initial begin\n"
          "    o.show();\n"
          "    o.put(); o.base();\n"
          "    o.whole();\n"
          "    o.shared();\n"
          "    $display(\"%0d %0d\", P::sq[0], P::sa[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 4 5\n6 8 2 9\n14 5\n3 40 5 3\n16 7 1 11\n15 16\n"
      "1 16 3\n40 2\n16 1 0\n1 21 22\n21 22\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(SuperSimulation, SuperReachesTheEventsMailboxesAndSemaphoresOfTheBase) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class P;\n"
          "    event ev;\n"
          "    semaphore sem;\n"
          "    mailbox #(int) mb;\n"
          "    function new(); sem = new(2); mb = new; endfunction\n"
          "  endclass\n"
          "  class D extends P;\n"
          "    function void fire(); -> ev; $display(\"%0d\", "
          "super.ev.triggered); endfunction\n"
          "    function int take(int n); return super.sem.try_get(n); "
          "endfunction\n"
          "    function void give(int v); void'(super.mb.try_put(v)); "
          "endfunction\n"
          "    function int held(); return super.mb.num(); endfunction\n"
          "    task next(output int v); super.mb.get(v); endtask\n"
          "  endclass\n"
          "  class K extends semaphore;\n"
          "    int puts;\n"
          "    function void put(int n = 1); puts++; super.put(n); "
          "endfunction\n"
          "    function int take(int n); return super.try_get(n); endfunction\n"
          "  endclass\n"
          "  class K2 extends K;\n"
          "    function void more(int n); super.put(n); endfunction\n"
          "  endclass\n"
          "  class M extends mailbox #(int);\n"
          "    function int add(int v); return super.try_put(v); endfunction\n"
          "    function int held(); return super.num(); endfunction\n"
          "    task next(output int v); super.get(v); endtask\n"
          "  endclass\n"
          "  D d = new;\n"
          "  K2 k = new;\n"
          "  M m = new;\n"
          "  int r[4];\n"
          "  initial begin\n"
          "    d.fire();\n"
          "    r[0] = d.take(1); r[1] = d.take(2);\n"
          "    $display(\"%0d %0d\", r[0], r[1]);\n"
          "    d.give(5); r[0] = d.held(); d.next(r[1]);\n"
          "    $display(\"%0d %0d\", r[0], r[1]);\n"
          "    k.more(2); r[0] = k.take(2); r[1] = k.take(1);\n"
          "    $display(\"%0d %0d %0d\", k.puts, r[0], r[1]);\n"
          "    r[0] = m.add(9); r[1] = m.held(); m.next(r[2]); r[3] = "
          "m.held();\n"
          "    $display(\"%0d %0d %0d %0d\", r[0], r[1], r[2], r[3]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1\n1 0\n1 5\n1 1 0\n1 1 9 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(SuperSim, TheArgumentsOfASuperCallAreReadInTheCallingClass) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class A;\n"
          "  function int g(int a); return a + 100; endfunction\n"
          "endclass\n"
          "class B extends A;\n"
          "  int x = 1;\n"
          "  function int f(int a); return a; endfunction\n"
          "  function void put(output int o); o = 7; endfunction\n"
          "  function automatic void bump(ref int r); r = r + 10; endfunction\n"
          "endclass\n"
          "class D extends B;\n"
          "  int x = 2;\n"
          "  function int own(); return super.f(x); endfunction\n"
          "  function int base(); return super.f(super.x); endfunction\n"
          "  function int far(); return super.g(x); endfunction\n"
          "  task late(output int o); o = super.f(x) * 10 + super.f(super.x); "
          "endtask\n"
          "  function void change();\n"
          "    super.bump(x);\n"
          "    $display(\"%0d %0d\", x, super.x);\n"
          "    super.put(x);\n"
          "    $display(\"%0d %0d\", x, super.x);\n"
          "  endfunction\n"
          "endclass\n"
          "module t;\n"
          "  D d = new;\n"
          "  int r;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d\", d.own(), d.base(), d.far());\n"
          "    d.late(r);\n"
          "    $display(\"%0d\", r);\n"
          "    d.change();\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 1 102\n21\n12 1\n7 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
