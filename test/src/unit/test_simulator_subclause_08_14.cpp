#include <gtest/gtest.h>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_class_object.h"
#include "helpers_scheduler.h"
#include "parser/ast_module.h"
#include "simulator/class_object.h"
#include "simulator/evaluation.h"

using namespace delta;

namespace {

TEST(OverriddenMemberSimulation, SubclassIsValidBaseObject) {
  SimFixture f;
  auto* packet = MakeClassType(f, "Packet", {"i"});
  auto* linked = MakeClassType(f, "LinkedPacket", {"i"});
  linked->parent = packet;

  EXPECT_TRUE(linked->IsA(packet));
  EXPECT_FALSE(packet->IsA(linked));
}

TEST(OverriddenMemberSimulation, MultiLevelSubclassIsValidBaseObject) {
  SimFixture f;
  auto* base = MakeClassType(f, "Base", {"x"});
  auto* mid = MakeClassType(f, "Mid", {"x"});
  mid->parent = base;
  auto* leaf = MakeClassType(f, "Leaf", {"x"});
  leaf->parent = mid;

  EXPECT_TRUE(leaf->IsA(base));
  EXPECT_TRUE(leaf->IsA(mid));
  EXPECT_FALSE(base->IsA(leaf));
}

TEST(OverriddenMemberSimulation, VirtualMethodDispatchesThroughVtable) {
  SimFixture f;
  auto* base = MakeClassType(f, "Packet", {});
  auto* derived = MakeClassType(f, "LinkedPacket", {});
  derived->parent = base;

  auto* base_get = f.arena.Create<ModuleItem>();
  base_get->kind = ModuleItemKind::kFunctionDecl;
  base_get->name = "get";
  auto* derived_get = f.arena.Create<ModuleItem>();
  derived_get->kind = ModuleItemKind::kFunctionDecl;
  derived_get->name = "get";

  base->vtable.push_back({"get", base_get, base});
  derived->vtable.push_back({"get", derived_get, derived});

  auto [handle, obj] = MakeObj(f, derived);
  EXPECT_EQ(obj->ResolveVirtualMethod("get"), derived_get);
}

TEST(OverriddenMemberSimulation, E2eSubclassHandleAssignedToBaseVariable) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Packet;\n"
      "  integer i;\n"
      "endclass\n"
      "class LinkedPacket extends Packet;\n"
      "  integer i;\n"
      "endclass\n"
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    LinkedPacket lp;\n"
      "    Packet p;\n"
      "    lp = new;\n"
      "    p = lp;\n"
      "    result = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"result", 1u}});
}

TEST(OverriddenMemberSimulation, E2eBasePropertyAccessThroughBaseHandle) {
  EXPECT_EQ(RunAndGet("class Packet;\n"
                      "  integer i = 1;\n"
                      "endclass\n"
                      "class LinkedPacket extends Packet;\n"
                      "  integer i = 2;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    LinkedPacket lp;\n"
                      "    Packet p;\n"
                      "    lp = new;\n"
                      "    p = lp;\n"
                      "    result = p.i;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            1u);
}

TEST(OverriddenMemberSimulation, E2eBaseMethodAccessThroughBaseHandle) {
  EXPECT_EQ(RunAndGet("class Packet;\n"
                      "  function integer get();\n"
                      "    get = 10;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class LinkedPacket extends Packet;\n"
                      "  function integer get();\n"
                      "    get = 20;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    LinkedPacket lp;\n"
                      "    Packet p;\n"
                      "    lp = new;\n"
                      "    p = lp;\n"
                      "    result = p.get();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            10u);
}

TEST(OverriddenMemberSimulation, E2eDerivedAccessSeesOverriddenMembers) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Packet;\n"
      "  integer i = 1;\n"
      "  function integer get();\n"
      "    get = 10;\n"
      "  endfunction\n"
      "endclass\n"
      "class LinkedPacket extends Packet;\n"
      "  integer i = 2;\n"
      "  function integer get();\n"
      "    get = 20;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int ri, rget;\n"
      "  initial begin\n"
      "    LinkedPacket lp;\n"
      "    lp = new;\n"
      "    ri = lp.i;\n"
      "    rget = lp.get();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"ri", 2u}, {"rget", 20u}});
}

TEST(OverriddenMemberSimulation, E2eBaseAndDerivedAccessContrast) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Packet;\n"
      "  integer i = 1;\n"
      "endclass\n"
      "class LinkedPacket extends Packet;\n"
      "  integer i = 2;\n"
      "endclass\n"
      "module t;\n"
      "  int r_base, r_derived;\n"
      "  initial begin\n"
      "    LinkedPacket lp;\n"
      "    Packet p;\n"
      "    lp = new;\n"
      "    p = lp;\n"
      "    r_base = p.i;\n"
      "    r_derived = lp.i;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r_base", 1u}, {"r_derived", 2u}});
}

TEST(OverriddenMemberSimulation, E2eNonOverriddenMemberAccessibleThroughBase) {
  EXPECT_EQ(RunAndGet("class Packet;\n"
                      "  integer x = 5;\n"
                      "endclass\n"
                      "class LinkedPacket extends Packet;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    LinkedPacket lp;\n"
                      "    Packet p;\n"
                      "    lp = new;\n"
                      "    p = lp;\n"
                      "    result = p.x;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            5u);
}

TEST(OverriddenMemberSimulation, WriteThroughBaseTypeTargetsBaseSlot) {
  SimFixture f;
  auto* base = MakeClassType(f, "Packet", {"i"});
  auto* derived = MakeClassType(f, "LinkedPacket", {"i"});
  derived->parent = base;

  auto [handle, obj] = MakeObj(f, derived);
  obj->properties["Packet::i"] = MakeLogic4VecVal(f.arena, 32, 1);
  obj->properties["LinkedPacket::i"] = MakeLogic4VecVal(f.arena, 32, 2);

  obj->SetPropertyForType("i", base, MakeLogic4VecVal(f.arena, 32, 7));
  EXPECT_EQ(obj->GetPropertyForType("i", base, f.arena).ToUint64(), 7u);
  EXPECT_EQ(obj->GetPropertyForType("i", derived, f.arena).ToUint64(), 2u);
}

TEST(OverriddenMemberSimulation,
     E2eBaseMethodReadsBasePropertyThroughBaseHandle) {
  EXPECT_EQ(RunAndGet("class Packet;\n"
                      "  integer i = 1;\n"
                      "  function integer get();\n"
                      "    get = i;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class LinkedPacket extends Packet;\n"
                      "  integer i = 2;\n"
                      "  function integer get();\n"
                      "    get = -i;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    LinkedPacket lp;\n"
                      "    Packet p;\n"
                      "    lp = new;\n"
                      "    p = lp;\n"
                      "    result = p.get();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            1u);
}

TEST(OverriddenMemberSimulation, E2eIntermediateHandleSeesIntermediateMember) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class A;\n"
      "  integer x = 1;\n"
      "endclass\n"
      "class B extends A;\n"
      "  integer x = 2;\n"
      "endclass\n"
      "class C extends B;\n"
      "  integer x = 3;\n"
      "endclass\n"
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    C c;\n"
      "    B b;\n"
      "    c = new;\n"
      "    b = c;\n"
      "    result = b.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"result", 2u}});
}

TEST(OverriddenMemberSimulation, E2eBasePropertyThroughBaseTypedArgument) {
  EXPECT_EQ(RunAndGet("class Packet;\n"
                      "  integer i = 1;\n"
                      "endclass\n"
                      "class LinkedPacket extends Packet;\n"
                      "  integer i = 2;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  function integer read_i(Packet p);\n"
                      "    read_i = p.i;\n"
                      "  endfunction\n"
                      "  initial begin\n"
                      "    LinkedPacket lp;\n"
                      "    lp = new;\n"
                      "    result = read_i(lp);\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            1u);
}

TEST(OverriddenMemberSimulation, E2eBaseMethodThroughBaseTypedArgument) {
  EXPECT_EQ(RunAndGet("class Packet;\n"
                      "  function integer get();\n"
                      "    get = 10;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class LinkedPacket extends Packet;\n"
                      "  function integer get();\n"
                      "    get = 20;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  function integer call_get(Packet p);\n"
                      "    call_get = p.get();\n"
                      "  endfunction\n"
                      "  initial begin\n"
                      "    LinkedPacket lp;\n"
                      "    lp = new;\n"
                      "    result = call_get(lp);\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            10u);
}

TEST(OverriddenMemberSimulation, ABaseHandleReachesTheBaseMemberOfEveryKind) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class P;\n"
      "  integer i = 1;\n"
      "  logic [3:0] w = 4'hF;\n"
      "  function integer get(); return i; endfunction\n"
      "  function integer twice(); return get() * 2; endfunction\n"
      "  task tk(output int o); o = 100; endtask\n"
      "  static function int sf(); return 40; endfunction\n"
      "endclass\n"
      "class L extends P;\n"
      "  integer i = 2;\n"
      "  logic [15:0] w = 16'hABCD;\n"
      "  function integer get(); return -i; endfunction\n"
      "  task tk(output int o); o = 200; endtask\n"
      "  static function int sf(); return 41; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10;\n"
      "  initial begin\n"
      "    automatic L lp = new;\n"
      "    automatic P p = lp;\n"
      "    automatic P q[$];\n"
      "    r1 = p.i; r2 = p.get(); r3 = p.w; r4 = p.sf();\n"
      "    p.tk(r5);\n"
      "    r6 = lp.twice();\n"
      "    p.i = 9; r7 = lp.i; r8 = p.i;\n"
      "    q.push_back(lp); r9 = q[0].get();\n"
      "    r10 = lp.w + lp.get() + lp.sf();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 1u},
                    {"r2", 1u},
                    {"r3", 15u},
                    {"r4", 40u},
                    {"r5", 100u},
                    {"r6", 2u},
                    {"r7", 2u},
                    {"r8", 9u},
                    {"r9", 9u},
                    {"r10", 44020u}});
}

TEST(OverriddenMemberSimulation, ABaseHandleReachesTheBaseMemberInEveryPlace) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package pk;\n"
      "  class P; int i = 1; function int get(); return i + 10; "
      "endfunction endclass\n"
      "  class L extends P; int i = 2; function int get(); return i + 20; "
      "endfunction endclass\n"
      "endpackage\n"
      "interface itf;\n"
      "  class IP; int i = 3; endclass\n"
      "  class IL extends IP; int i = 4; endclass\n"
      "  function automatic int t(); IL l = new; IP p = l; return p.i; "
      "endfunction\n"
      "endinterface\n"
      "module t;\n"
      "  int r1, r2, r3, r4, r5;\n"
      "  itf i();\n"
      "  class MP; int i = 7; endclass\n"
      "  class ML extends MP; int i = 8; endclass\n"
      "  if (1) begin : g\n"
      "    class GP; int i = 9; endclass\n"
      "    class GL extends GP; int i = 10; endclass\n"
      "    function automatic int t(); GL l = new; GP p = l; return p.i; "
      "endfunction\n"
      "  end\n"
      "  initial begin\n"
      "    automatic pk::L l = new;\n"
      "    automatic pk::P p = l;\n"
      "    automatic ML ml = new;\n"
      "    automatic MP mp = ml;\n"
      "    r1 = p.i + p.get(); r2 = i.t(); r3 = mp.i; r4 = g.t();\n"
      "    r5 = l.get();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(
      f, design,
      {{"r1", 12u}, {"r2", 3u}, {"r3", 7u}, {"r4", 9u}, {"r5", 22u}});
}

TEST(OverriddenMemberSimulation,
     ABaseHandleReachedThroughAnyExpressionReachesTheBaseMember) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class P;\n"
      "  integer i = 1;\n"
      "  logic [3:0] w = 4'hF;\n"
      "  static int s = 30;\n"
      "  function integer get(); return i; endfunction\n"
      "endclass\n"
      "class L extends P;\n"
      "  integer i = 2;\n"
      "  logic [15:0] w = 16'hABCD;\n"
      "  static int s = 31;\n"
      "  function integer get(); return -i; endfunction\n"
      "endclass\n"
      "class Holder; P h; endclass\n"
      "module t;\n"
      "  int r1, r2, r3, r4;\n"
      "  function automatic P mk(); L l = new; return l; endfunction\n"
      "  initial begin\n"
      "    automatic L lp = new;\n"
      "    automatic P p = lp;\n"
      "    automatic P arr[2];\n"
      "    automatic Holder ho = new;\n"
      "    r1 = p.s;\n"
      "    r2 = mk().get();\n"
      "    arr[1] = lp; r3 = arr[1].i;\n"
      "    ho.h = lp; r4 = ho.h.w;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 30u}, {"r2", 1u}, {"r3", 1u}, {"r4", 15u}});
}

TEST(OverriddenMemberSimulation,
     AHandleReachesTheEnumNameOrPropertyOfItsClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class P;\n"
                       "    typedef enum {A = 3, B = 4} e_t;\n"
                       "    int c = 7;\n"
                       "  endclass\n"
                       "  class D extends P;\n"
                       "    int A = 9;\n"
                       "    typedef enum {c = 5} d_t;\n"
                       "  endclass\n"
                       "  D d = new;\n"
                       "  P p = d;\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d\", p.A, p.B, p.c);\n"
                       "    $display(\"%0d %0d %0d\", d.A, d.B, d.c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 4 7\n9 4 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(OverriddenMemberSimulation, TheClassOfTheHandleDecidesHoweverItIsHeld) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class P;\n"
          "    integer i = 1;\n"
          "    string n = \"base\";\n"
          "    static int s = 30;\n"
          "    function integer get();\n"
          "      return i;\n"
          "    endfunction\n"
          "    function void put_static();\n"
          "      this.s = 33;\n"
          "    endfunction\n"
          "  endclass\n"
          "  class L extends P;\n"
          "    integer i = 2;\n"
          "    int n = 77;\n"
          "    static int s = 31;\n"
          "    function integer get();\n"
          "      return -i;\n"
          "    endfunction\n"
          "    function int base_static();\n"
          "      return super.s;\n"
          "    endfunction\n"
          "  endclass\n"
          "  class H;\n"
          "    P h;\n"
          "    P kids[2];\n"
          "    P many[$];\n"
          "    static P one;\n"
          "  endclass\n"
          "  L l = new;\n"
          "  P p;\n"
          "  P qu[$];\n"
          "  P aa[string];\n"
          "  H ho = new;\n"
          "  function automatic P mk();\n"
          "    return l;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    p = l; qu.push_back(l); aa[\"k\"] = l; H::one = l;\n"
          "    ho.h = l; ho.kids[1] = l; ho.many.push_back(l);\n"
          "    $display(\"%0d %0d %0d\", qu[0].i, aa[\"k\"].i, H::one.i);\n"
          "    $display(\"%0d %0d %0d\", ho.h.i, ho.kids[1].i, ho.many[0].i);\n"
          "    $display(\"%0d %0d %0d\", mk().i, mk().get(), H::one.get());\n"
          "    $display(\"%0d %0d %0d\", ho.h.get(), ho.kids[1].get(),\n"
          "             ho.many[0].get());\n"
          "    $display(\"%s %s %0d\", ho.h.n, mk().n, l.n);\n"
          "    l.put_static();\n"
          "    $display(\"%0d %0d %0d %0d\", p.s, ho.h.s, l.base_static(), "
          "l.s);\n"
          "    p.s = 34; ho.h.i = 8;\n"
          "    $display(\"%0d %0d %0d %0d\", P::s, L::s, p.i, l.i);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 1\n1 1 1\n1 1 1\n1 1 1\nbase base 77\n33 33 33 31\n34 31 8 2\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(OverriddenMemberSimulation,
     DISABLED_ABaseHandleReachesTheMemberOfANestedSiblingBase) {
  EXPECT_EQ(RunAndGet("class Out;\n"
                      "  class NP;\n"
                      "    int i = 5;\n"
                      "  endclass\n"
                      "  class NL extends NP;\n"
                      "    int i = 6;\n"
                      "  endclass\n"
                      "  static function int t();\n"
                      "    NL l = new;\n"
                      "    NP p = l;\n"
                      "    return p.i;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int r;\n"
                      "  initial r = Out::t();\n"
                      "endmodule\n",
                      "r"),
            5u);
}

TEST(OverriddenMemberSimulation,
     EachClassKeepsItsOwnQueueDynamicAndFixedArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class P;\n"
          "    int q[$];\n"
          "    int d[];\n"
          "    int a[2] = '{1, 2};\n"
          "    function void put();\n"
          "      q.push_back(5); d = new[3]; d[2] = 6; a[0] = 7;\n"
          "    endfunction\n"
          "    function int sum();\n"
          "      return q.size() * 1000 + d.size() * 100 + a[0] * 10 + a[1];\n"
          "    endfunction\n"
          "  endclass\n"
          "  class D extends P;\n"
          "    int q[$];\n"
          "    int d[];\n"
          "    int a[2] = '{3, 4};\n"
          "    function int own();\n"
          "      return q.size() * 1000 + d.size() * 100 + a[0] * 10 + a[1];\n"
          "    endfunction\n"
          "  endclass\n"
          "  D o = new;\n"
          "  P p = o;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d\", o.sum(), o.own());\n"
          "    p.put();\n"
          "    $display(\"%0d %0d\", o.sum(), o.own());\n"
          "    $display(\"%0d %0d %0d %0d\", p.q.size(), p.d[2], p.a[0], "
          "p.a[1]);\n"
          "    $display(\"%0d %0d %0d %0d\", o.q.size(), o.d.size(), o.a[0], "
          "o.a[1]);\n"
          "    o.a[1] = 8; o.q.push_back(1); o.q.push_back(2);\n"
          "    p.a[1] = 9; p.d.delete();\n"
          "    $display(\"%0d %0d\", o.sum(), o.own());\n"
          "  end\n"
          "endmodule\n",
          f),
      "12 34\n1372 34\n1 6 7 2\n0 0 3 4\n1079 2038\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(OverriddenMemberSimulation,
     AnArrayHiddenByAnotherKindOfMemberKeepsItsElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class P;\n"
          "    int x[$];\n"
          "    int m[2][2] = '{'{1, 2}, '{3, 4}};\n"
          "    int b[2][2];\n"
          "    int s[string];\n"
          "    int w[3];\n"
          "    function void fill();\n"
          "      x.push_back(4); x.push_back(5); s[\"k\"] = 10; w[1] = 6; b = "
          "m;\n"
          "    endfunction\n"
          "  endclass\n"
          "  class D extends P;\n"
          "    int x[2] = '{8, 9};\n"
          "    int m[2][2] = '{'{5, 6}, '{7, 8}};\n"
          "    int s = 3;\n"
          "    int w = 11;\n"
          "  endclass\n"
          "  D o = new;\n"
          "  P p = o;\n"
          "  initial begin\n"
          "    p.fill();\n"
          "    $display(\"%0d %0d %0d %0d\", p.x.size(), p.x[1], o.x[0], "
          "o.x[1]);\n"
          "    p.m[0][1] = 20; o.m[0][1] = 60;\n"
          "    $display(\"%0d %0d %0d %0d\", p.m[0][1], p.m[1][1], o.m[0][1], "
          "o.m[1][1]);\n"
          "    $display(\"%0d %0d %0d\", p.b[0][1], p.b[1][0], o.b[1][1]);\n"
          "    $display(\"%0d %0d %0d %0d\", p.s[\"k\"], o.s, p.w[1], o.w);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 5 8 9\n20 4 60 8\n2 3 4\n10 3 6 11\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(OverriddenMemberSimulation,
     EachClassKeepsItsOwnHandlesEventMailboxAndSemaphore) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class K;\n"
          "    int v;\n"
          "    function new(int n); v = n; endfunction\n"
          "  endclass\n"
          "  class P;\n"
          "    event e;\n"
          "    semaphore s = new(1);\n"
          "    mailbox #(int) m = new;\n"
          "    K h[2];\n"
          "    int a[3] = '{1, 2, 3};\n"
          "    int hits;\n"
          "    function void set(); h[1] = new(4); void'(m.try_put(10)); "
          "endfunction\n"
          "    task watch(); @e; hits++; endtask\n"
          "    function int total();\n"
          "      int n = 0;\n"
          "      foreach (a[i]) n += a[i];\n"
          "      return n;\n"
          "    endfunction\n"
          "  endclass\n"
          "  class D extends P;\n"
          "    event e;\n"
          "    semaphore s = new(5);\n"
          "    mailbox #(int) m = new;\n"
          "    K h[2];\n"
          "    int a[2] = '{30, 40};\n"
          "    function int own();\n"
          "      int n = 0;\n"
          "      foreach (a[i]) n += a[i];\n"
          "      return n;\n"
          "    endfunction\n"
          "  endclass\n"
          "  function automatic void bump(ref int x); x += 100; endfunction\n"
          "  D o = new;\n"
          "  P p = o;\n"
          "  int r[2];\n"
          "  initial begin\n"
          "    o.set(); o.h[1] = new(9);\n"
          "    $display(\"%0d %0d\", p.h[1].v, o.h[1].v);\n"
          "    r[0] = p.m.num(); r[1] = o.m.num();\n"
          "    $display(\"%0d %0d\", r[0], r[1]);\n"
          "    r[0] = p.s.try_get(2); r[1] = o.s.try_get(2);\n"
          "    $display(\"%0d %0d\", r[0], r[1]);\n"
          "    $display(\"%0d %0d\", o.total(), o.own());\n"
          "    bump(p.a[1]); bump(o.a[0]);\n"
          "    $display(\"%p %p\", p.a, o.a);\n"
          "    fork o.watch(); join_none\n"
          "    #1 -> o.e;\n"
          "    #1 r[0] = o.hits; -> p.e;\n"
          "    #1 $display(\"%0d %0d\", r[0], o.hits);\n"
          "  end\n"
          "endmodule\n",
          f),
      "4 9\n1 0\n0 1\n6 70\n'{1, 102, 3} '{130, 40}\n0 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(OverriddenMemberSimulation,
     AWaitThroughABaseHandleWatchesTheBaseProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class P;\n"
          "    int i = 1;\n"
          "    bit b;\n"
          "  endclass\n"
          "  class D extends P;\n"
          "    int i = 2;\n"
          "    bit b;\n"
          "  endclass\n"
          "  class Holder;\n"
          "    P h;\n"
          "  endclass\n"
          "  D o = new;\n"
          "  P p = o;\n"
          "  Holder ho = new;\n"
          "  int any, rise, level, held, own;\n"
          "  initial begin\n"
          "    ho.h = o;\n"
          "    fork\n"
          "      @(p.i) any = $time;\n"
          "      @(posedge p.b) rise = $time;\n"
          "      wait (p.i == 3) level = $time;\n"
          "      @(ho.h.i) held = $time;\n"
          "      @(o.i) own = $time;\n"
          "      begin\n"
          "        #1 o.i = 3; o.b = 1;\n"
          "        #1 p.i = 3; p.b = 1;\n"
          "      end\n"
          "    join\n"
          "    $display(\"%0d %0d %0d %0d %0d\", any, rise, level, held,\n"
          "             own);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 2 2 2 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(OverriddenMemberSimulation,
     AMethodsEventControlWatchesThePropertyOfItsOwnClass) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class P;\n"
                 "    int i = 1;\n"
                 "    int bare, self;\n"
                 "    task wait_bare();\n"
                 "      @(i) bare = $time;\n"
                 "    endtask\n"
                 "    task wait_this();\n"
                 "      @(this.i) self = $time;\n"
                 "    endtask\n"
                 "    function void put(int v);\n"
                 "      i = v;\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  class D extends P;\n"
                 "    int i = 2;\n"
                 "    int above, own;\n"
                 "    task wait_super();\n"
                 "      @(super.i) above = $time;\n"
                 "    endtask\n"
                 "    task wait_own();\n"
                 "      @(i) own = $time;\n"
                 "    endtask\n"
                 "  endclass\n"
                 "  D o = new;\n"
                 "  initial begin\n"
                 "    fork\n"
                 "      o.wait_bare();\n"
                 "      o.wait_this();\n"
                 "      o.wait_super();\n"
                 "      o.wait_own();\n"
                 "      begin\n"
                 "        #1 o.i = 5;\n"
                 "        #1 o.put(6);\n"
                 "      end\n"
                 "    join\n"
                 "    $display(\"%0d %0d %0d %0d\", o.bare, o.self, o.above,\n"
                 "             o.own);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 2 2 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(OverriddenMemberSimulation,
     AMonitorThroughABaseHandleFollowsTheBaseProperty) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class P;\n"
                       "    int i = 1;\n"
                       "  endclass\n"
                       "  class D extends P;\n"
                       "    int i = 2;\n"
                       "  endclass\n"
                       "  D o = new;\n"
                       "  P p = o;\n"
                       "  initial begin\n"
                       "    $monitor(\"%0d\", p.i);\n"
                       "    #1 o.i = 9;\n"
                       "    #1 p.i = 4;\n"
                       "    #1 o.i = 8;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(OverriddenMemberSimulation,
     ABaseMethodWritesTheBasesStaticStructureBehindAnotherMember) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  typedef struct { int a[2]; } st_t;\n"
                "  typedef struct { int b; } other_t;\n"
                "  class B;\n"
                "    static st_t s;\n"
                "    function void set(int i, int v); s.a[i] = v; endfunction\n"
                "  endclass\n"
                "  class D extends B;\n"
                "    other_t s;\n"
                "  endclass\n"
                "  D d;\n"
                "  initial begin\n"
                "    d = new;\n"
                "    d.set(0, 3);\n"
                "    d.set(1, 7);\n"
                "    $display(\"%0d %0d\", B::s.a[0], B::s.a[1]);\n"
                "  end\n"
                "endmodule\n",
                f),
            "3 7\n");
}

TEST(OverriddenMemberSimulation,
     AMethodIsCalledThroughThePropertyThatHidesTheBasesStaticOne) {
  EXPECT_EQ(
      RunAndGet("class S;\n"
                "  int v;\n"
                "  function new(int v); this.v = v; endfunction\n"
                "  function int k(); return v; endfunction\n"
                "endclass\n"
                "class B;\n"
                "  static S h = new(1);\n"
                "  S own = new(3);\n"
                "  function int of_base(); return h.k(); endfunction\n"
                "endclass\n"
                "class D extends B;\n"
                "  S h = new(2);\n"
                "  function int of_derived(); return h.k(); endfunction\n"
                "  function int inherited(); return own.k(); endfunction\n"
                "endclass\n"
                "module t;\n"
                "  int r;\n"
                "  D d = new;\n"
                "  initial\n"
                "    r = d.of_base() * 100 + d.of_derived() * 10 +\n"
                "        d.inherited();\n"
                "endmodule\n",
                "r"),
      123u);
}

TEST(HiddenTaggedUnion, KeepsATagOfItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef union tagged { int n; int b; } ut;
  class B;
    ut u;
  endclass
  class D extends B;
    ut u;
    function void set();
      super.u = tagged n 7;
      u = tagged b 8;
    endfunction
    function int hidden(); return super.u.n; endfunction
    function int own(); return u.b; endfunction
  endclass
  D d;
  B b;
  initial begin
    d = new;
    b = d;
    b.u = tagged n 5;
    d.u = tagged b 3;
    $display("%0d %0d", b.u.n, d.u.b);
    d.set();
    $display("%0d %0d", b.u.n, d.u.b);
    $display("%0d %0d", d.hidden(), d.own());
  end
endmodule
)",
                       f),
            "5 3\n"
            "7 8\n"
            "7 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
