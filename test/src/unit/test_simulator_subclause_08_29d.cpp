#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ClassGcSim, ObjectHeldInAProgramPackageOrUnitVariableSurvives) {
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "program p;\n"
        "  C h, z;\n"
        "  initial begin\n"
        "    h = new;\n"
        "    #10 $display(\"%0d\", h.x);\n"
        "  end\n"
        "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
        "endprogram\n"
        "module m; p u(); endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "7\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "package P;\n"
        "  class C; int x = 7; endclass\n"
        "  C h;\n"
        "endpackage\n"
        "module m;\n"
        "  P::C o, l, z;\n"
        "  initial begin\n"
        "    o = new;\n"
        "    P::h = o;\n"
        "    o = null;\n"
        "    #10 l = P::h;\n"
        "    $display(\"%0d\", l.x);\n"
        "  end\n"
        "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "7\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "C h;\n"
        "module m;\n"
        "  C z;\n"
        "  initial begin\n"
        "    h = new;\n"
        "    #10 $display(\"%0d\", h.x);\n"
        "  end\n"
        "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "7\n");
  }
}

TEST(ClassGcSim, ObjectHeldInASuspendedSubroutineLocalSurvives) {
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "class D;\n"
        "  task t();\n"
        "    C c = new;\n"
        "    #10 $display(\"%0d\", c.x);\n"
        "  endtask\n"
        "endclass\n"
        "module m;\n"
        "  C z;\n"
        "  D d;\n"
        "  task automatic t();\n"
        "    C c = new;\n"
        "    #10 $display(\"%0d\", c.x);\n"
        "  endtask\n"
        "  initial t();\n"
        "  initial begin\n"
        "    d = new;\n"
        "    d.t();\n"
        "  end\n"
        "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "7\n7\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "module m;\n"
        "  C obj, z;\n"
        "  task automatic use_obj(C c);\n"
        "    #10 $display(\"%0d\", c.x);\n"
        "  endtask\n"
        "  initial begin\n"
        "    obj = new;\n"
        "    fork\n"
        "      use_obj(obj);\n"
        "      use_obj(obj);\n"
        "    join_none\n"
        "    #1 obj = null;\n"
        "  end\n"
        "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "7\n7\n");
  }
}

TEST(ClassGcSim, ObjectHeldInAStaticLocalBetweenCallsSurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "module m;\n"
      "  C z;\n"
      "  function void f(bit first);\n"
      "    static C s;\n"
      "    if (first) s = new;\n"
      "    else $display(\"%0d\", s.x);\n"
      "  endfunction\n"
      "  task tk(bit first);\n"
      "    static C s;\n"
      "    if (first) s = new;\n"
      "    else $display(\"%0d\", s.x);\n"
      "  endtask\n"
      "  initial begin\n"
      "    f(1);\n"
      "    tk(1);\n"
      "    #10 f(0);\n"
      "    tk(0);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "7\n7\n");
}

TEST(ClassGcSim, ObjectHeldInASpecializationsStaticPropertySurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; function new(int v); x = v; endfunction endclass\n"
      "class S #(int N = 1); static C s; endclass\n"
      "module m;\n"
      "  C o, l2, l3, z;\n"
      "  initial begin\n"
      "    o = new(2);\n"
      "    S#(2)::s = o;\n"
      "    o = new(3);\n"
      "    S#(3)::s = o;\n"
      "    o = null;\n"
      "    #10 l2 = S#(2)::s;\n"
      "    l3 = S#(3)::s;\n"
      "    $display(\"%0d %0d\", l2.x, l3.x);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new(0); end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "2 3\n");
}

TEST(ClassGcSim, ObjectHeldThroughAnInterfaceClassHandleSurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "interface class I; pure virtual function int get(); endclass\n"
      "class C implements I; int x = 7; virtual function int get(); return x; "
      "endfunction endclass\n"
      "module m;\n"
      "  I h;\n"
      "  C c, z;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    h = c;\n"
      "    c = null;\n"
      "    #10 $display(\"%0d\", h.get());\n"
      "  end\n"
      "  initial begin\n"
      "    automatic I ah;\n"
      "    automatic C ac = new;\n"
      "    ah = ac;\n"
      "    ac = null;\n"
      "    #10 $display(\"%0d\", ah.get());\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "7\n7\n");
}

TEST(ClassGcSim, ObjectHeldInANestedQueueSurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "class H; C mq[int][$]; endclass\n"
      "module m;\n"
      "  C z;\n"
      "  C q[$][$];\n"
      "  C mq[int][$];\n"
      "  H h = new;\n"
      "  initial begin\n"
      "    z = new;\n"
      "    q.push_back({z});\n"
      "    z = new;\n"
      "    mq[0] = {z};\n"
      "    z = new;\n"
      "    h.mq[0] = {z};\n"
      "    z = null;\n"
      "    #10 $display(\"%0d %0d %0d\", q[0][0].x, mq[0][0].x, "
      "h.mq[0][0].x);\n"
      "  end\n"
      "  initial begin\n"
      "    automatic C aq[$][$];\n"
      "    automatic C amq[int][$];\n"
      "    automatic C t = new;\n"
      "    aq.push_back({t});\n"
      "    t = new;\n"
      "    amq[0] = {t};\n"
      "    t = null;\n"
      "    #10 $display(\"%0d %0d\", aq[0][0].x, amq[0][0].x);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "7 7 7\n7 7\n");
}

TEST(ClassGcSim, DISABLED_ObjectHeldInANestedAssociativeArraySurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "module m;\n"
      "  C z;\n"
      "  C m2[string][int];\n"
      "  initial begin\n"
      "    m2[\"k\"][0] = new;\n"
      "    #10 $display(\"%0d\", m2[\"k\"][0].x);\n"
      "  end\n"
      "  initial begin\n"
      "    automatic C am2[string][int];\n"
      "    am2[\"k\"][0] = new;\n"
      "    #10 $display(\"%0d\", am2[\"k\"][0].x);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "7\n7\n");
}

TEST(ClassGcSim, ObjectHeldInAnObjectsContainerPropertySurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "class H; C q[$]; C m[int]; mailbox #(C) mb = new; endclass\n"
      "module m;\n"
      "  C z, g;\n"
      "  H h;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    g = new;\n"
      "    h.q.push_back(g);\n"
      "    g = null;\n"
      "    h.m[0] = new;\n"
      "    begin\n"
      "      automatic C c = new;\n"
      "      void'(h.mb.try_put(c));\n"
      "    end\n"
      "    #10 void'(h.mb.try_get(g));\n"
      "    $display(\"%0d %0d %0d\", h.q[0].x, h.m[0].x, g.x);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "7 7 7\n");
}

TEST(ClassGcSim, ObjectHeldInAnElementOfAnArrayOfStructuresSurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x; function new(int v); x = v; endfunction endclass\n"
      "typedef struct { C h; byte n; } st;\n"
      "module m;\n"
      "  C o, z;\n"
      "  st one [2];\n"
      "  st two [2][3:2];\n"
      "  initial begin\n"
      "    o = new(5); one[0].h = o;\n"
      "    o = new(6); one[1].h = o;\n"
      "    o = new(7); two[1][2].h = o;\n"
      "    o = null;\n"
      "    #10 o = one[0].h; $display(\"%0d\", o.x);\n"
      "    o = one[1].h; $display(\"%0d\", o.x);\n"
      "    o = two[1][2].h; $display(\"%0d\", o.x);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new(1); end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "5\n6\n7\n");
}

TEST(ClassGcSim, ObjectHeldInAStructureMemberSurvivesWhereverTheStructureIs) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "  int x;\n"
      "  function new(int v);\n"
      "    x = v;\n"
      "  endfunction\n"
      "endclass\n"
      "typedef struct { C h; int i; } st;\n"
      "class K;\n"
      "  st p;\n"
      "  static st sp;\n"
      "endclass\n"
      "module m;\n"
      "  C z;\n"
      "  K k;\n"
      "  st q[$];\n"
      "  st d[];\n"
      "  st a[int];\n"
      "  st nb;\n"
      "  st bl;\n"
      "  st t, empty;\n"
      "  C r [8];\n"
      "  initial begin\n"
      "    automatic st al;\n"
      "    al.h = new(1);\n"
      "    k = new;\n"
      "    k.p.h = new(2);\n"
      "    K::sp.h = new(3);\n"
      "    t.h = new(4);\n"
      "    q.push_back(t);\n"
      "    t.h = new(5);\n"
      "    d = new[1];\n"
      "    d[0] = t;\n"
      "    t.h = new(6);\n"
      "    a[0] = t;\n"
      "    t.h = new(7);\n"
      "    nb <= #5 t;\n"
      "    t.h = new(8);\n"
      "    fork\n"
      "      bl = #5 t;\n"
      "    join_none\n"
      "    #1 t = empty;\n"
      "    #9;\n"
      "    r[0] = al.h;\n"
      "    r[1] = k.p.h;\n"
      "    r[2] = K::sp.h;\n"
      "    r[3] = q[0].h;\n"
      "    r[4] = d[0].h;\n"
      "    r[5] = a[0].h;\n"
      "    r[6] = nb.h;\n"
      "    r[7] = bl.h;\n"
      "    foreach (r[i]) $display(\"%0d\", r[i].x);\n"
      "  end\n"
      "  initial repeat (5) begin\n"
      "    #1 repeat (50) z = new(0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1\n2\n3\n4\n5\n6\n7\n8\n");
}

TEST(ClassGcSim, ObjectHeldInAnArrayMemberOfAStructureSurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "  int x;\n"
      "  function new(int v);\n"
      "    x = v;\n"
      "  endfunction\n"
      "endclass\n"
      "typedef struct { C h; int i; } st;\n"
      "module m;\n"
      "  C z, r, s;\n"
      "  struct { C h [3]; byte n; } u;\n"
      "  struct { st s [3]; byte n; } v;\n"
      "  initial begin\n"
      "    for (int i = 0; i < 3; i++) begin\n"
      "      u.h[i] = new(i + 1);\n"
      "      v.s[i].h = new(i + 4);\n"
      "    end\n"
      "    #10;\n"
      "    for (int i = 0; i < 3; i++) begin\n"
      "      r = u.h[i];\n"
      "      s = v.s[i].h;\n"
      "      $display(\"%0d %0d\", r.x, s.x);\n"
      "    end\n"
      "  end\n"
      "  initial repeat (5) begin\n"
      "    #1 repeat (50) z = new(0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1 4\n2 5\n3 6\n");
}

TEST(ClassGcSim, ObjectHeldInACheckerVariableSurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "checker ck;\n"
      "  C h = new;\n"
      "endchecker\n"
      "module m;\n"
      "  C z;\n"
      "  ck c1 ();\n"
      "  initial #10 $display(\"%0d\", c1.h.x);\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "7\n");
}

TEST(ClassGcSim, AWaitingValueThatNamesNoUsersObjectIsAssignedAsItWas) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  longint v;\n"
                       "  mailbox #(int) a, b;\n"
                       "  initial begin\n"
                       "    v = #1 64'h5AC3;\n"
                       "    $display(\"%0h\", v);\n"
                       "    a = new;\n"
                       "    b = #1 a;\n"
                       "    $display(\"%0d\", b == a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5ac3\n1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
