#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ClassScopeCallSim, ABaseMethodNamedByScopeReadsTheBasesOwnProperty) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class B;\n"
                       "  int x = 1;\n"
                       "  function int get(); return x; endfunction\n"
                       "endclass\n"
                       "class M extends B; endclass\n"
                       "class D extends M;\n"
                       "  int x = 2;\n"
                       "  function int get(); return x; endfunction\n"
                       "  function int all();\n"
                       "    return B::get() * 100 + M::get() * 10 + get();\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  D d = new;\n"
                       "  initial $display(\"%0d\", d.all());\n"
                       "endmodule\n",
                       f),
            "112\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, ABaseTaskNamedByScopeRunsAsATaskOfTheObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class B;\n"
                       "  int x = 1;\n"
                       "  task t(output int o); #3 o = x; endtask\n"
                       "endclass\n"
                       "class D extends B;\n"
                       "  int x = 2;\n"
                       "  task t(output int o);\n"
                       "    B::t(o);\n"
                       "    o = o * 10 + x;\n"
                       "  endtask\n"
                       "endclass\n"
                       "module t;\n"
                       "  D d = new;\n"
                       "  int r;\n"
                       "  initial begin\n"
                       "    d.t(r);\n"
                       "    $display(\"%0d %0d\", r, $time);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "12 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, ASpecializedBasesMethodNamedByScopeKeepsItsParameter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class B #(int W = 4);\n"
                 "  int x = 1;\n"
                 "  function int get(); return x + W; endfunction\n"
                 "endclass\n"
                 "class D extends B #(8);\n"
                 "  int x = 5;\n"
                 "  function int all(); return B#(8)::get(); endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  D d = new;\n"
                 "  initial $display(\"%0d\", d.all());\n"
                 "endmodule\n",
                 f),
      "9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, AnInheritedStaticMethodReadsTheParameterOfItsOwnClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "class B #(int W = 4);\n"
                "  static function int get(); return W; endfunction\n"
                "endclass\n"
                "class D #(int W = 2) extends B #(8);\n"
                "  static function int own(); return W; endfunction\n"
                "endclass\n"
                "module t;\n"
                "  initial $display(\"%0d %0d\", D#(3)::get(), D#(3)::own());\n"
                "endmodule\n",
                f),
            "8 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, TheClassesOwnNameKeepsTheRunningSpecialization) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C #(int W = 1);\n"
          "  static function int width(); return W; endfunction\n"
          "  static function int own(); return C::width(); endfunction\n"
          "  static function int preset(); return C#()::width(); endfunction\n"
          "endclass\n"
          "module t;\n"
          "  initial $display(\"%0d %0d\", C#(4)::own(), C#(4)::preset());\n"
          "endmodule\n",
          f),
      "4 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim,
     ActualsAndArgumentsBeforeAScopeCallTakeTheCallersNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C #(int A = 0, int B = 0);\n"
          "  int v;\n"
          "  static function int f(int x = 0); return A * 100 + B * 10 + x; "
          "endfunction\n"
          "  function new(int x = 0); v = x; endfunction\n"
          "  static task t(int x, output int o); #1 o = A * 10 + x; endtask\n"
          "endclass\n"
          "module t;\n"
          "  parameter A = 1, B = 2;\n"
          "  C #(7) c;\n"
          "  int r;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d\", C#(B, A)::f(), C#(7)::f(A));\n"
          "    c = C#(7)::new(A);\n"
          "    C#(7)::t(A, r);\n"
          "    $display(\"%0d %0d\", c.v, r);\n"
          "  end\n"
          "endmodule\n",
          f),
      "210 701\n1 71\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, AnOutputActualNamedLikeAClassParameterIsTheCallers) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C #(int A = 0);\n"
          "  static function void put(output int x); x = A + 30; endfunction\n"
          "  static task late(output int x); #1 x = A + 40; endtask\n"
          "endclass\n"
          "module t;\n"
          "  initial begin\n"
          "    automatic int A = 1;\n"
          "    C#(7)::put(A);\n"
          "    $display(\"%0d\", A);\n"
          "    C#(7)::late(A);\n"
          "    $display(\"%0d\", A);\n"
          "  end\n"
          "endmodule\n",
          f),
      "37\n47\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, ALocalNamedLikeAParameterIsNotSeenByTheClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C #(int W = 1);\n"
                       "  int v;\n"
                       "  function new(); v = W; endfunction\n"
                       "  static function int get(); return W; endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  initial begin\n"
                       "    automatic int W = 9;\n"
                       "    automatic C #(4) c = new;\n"
                       "    $display(\"%0d %0d %0d\", c.v, c.get(), W);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4 4 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, AFormalOfATypeParameterTakesTheCalledClassesType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class B #(type T = int);\n"
                       "  T v;\n"
                       "  function new(T x); v = x; endfunction\n"
                       "  function int take(T x); return int'(x); endfunction\n"
                       "endclass\n"
                       "class A #(type T = int);\n"
                       "  static function void run(B #(byte unsigned) b);\n"
                       "    automatic B #(byte unsigned) n = new(300);\n"
                       "    $display(\"%0d %0d\", b.take(300), n.v);\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  B #(byte unsigned) b = new(1);\n"
                       "  initial A#(int)::run(b);\n"
                       "endmodule\n",
                       f),
            "44 44\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, AMethodsReturnRangeReadsAConstantOfItsModule) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  localparam K = 12;\n"
                "  class C;\n"
                "    function logic [K-1:0] f(); return 16'hABCD; endfunction\n"
                "    static function logic [K+3:0] g(); return 20'hFABCD; "
                "endfunction\n"
                "  endclass\n"
                "  C c = new;\n"
                "  initial $display(\"%h %h\", c.f(), C::g());\n"
                "endmodule\n",
                f),
            "bcd abcd\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, ADottedCallRunsTheInstancesFunctionNotTheClasses) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class u;\n"
                       "  static function int f(); return 6; endfunction\n"
                       "endclass\n"
                       "module sub;\n"
                       "  function automatic int f(); return 5; endfunction\n"
                       "  initial #1 $display(\"%0d\", u::f());\n"
                       "endmodule\n"
                       "module t;\n"
                       "  sub u();\n"
                       "  initial $display(\"%0d\", u.f());\n"
                       "endmodule\n",
                       f),
            "5\n6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeCallSim, AStaticTasksArgumentsAreTheCallingObjectsProperties) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  static task t(int x, output int o); #1 o = x + 1; endtask\n"
                 "endclass\n"
                 "class U;\n"
                 "  int p = 6, q;\n"
                 "  task run(); C::t(p, q); endtask\n"
                 "endclass\n"
                 "module t;\n"
                 "  U u = new;\n"
                 "  initial begin\n"
                 "    u.run();\n"
                 "    $display(\"%0d %0d\", u.p, u.q);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "6 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim,
     EveryWriteInANestedClassReachesTheContainingClassPastTheModulesName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("int n = 3;\n"
                 "class Outer;\n"
                 "  static int n = 1;\n"
                 "  static int m = 2;\n"
                 "  class Inner;\n"
                 "    function void put(output int r); r = 10; endfunction\n"
                 "    function void more(inout int r); r = r + 1; endfunction\n"
                 "    task run();\n"
                 "      int k;\n"
                 "      bit [7:0] a = 200;\n"
                 "      put(n);\n"
                 "      $display(\"%0d\", n);\n"
                 "      more(n);\n"
                 "      $display(\"%0d\", n);\n"
                 "      n = #1 12;\n"
                 "      $display(\"%0d\", n);\n"
                 "      {n, $unit::n, m} = {32'd13, 32'd5, 32'd14};\n"
                 "      $display(\"%0d %0d\", n, m);\n"
                 "      k = (n = 15);\n"
                 "      $display(\"%0d %0d\", k, n);\n"
                 "      void'($sscanf(\"16\", \"%d\", n));\n"
                 "      $display(\"%0d\", n);\n"
                 "      n <= 17;\n"
                 "      #1 $display(\"%0d\", n);\n"
                 "      {>>{n}} = 32'd18;\n"
                 "      $display(\"%0d\", n);\n"
                 "      n = a + a;\n"
                 "      $display(\"%0d\", n);\n"
                 "    endtask\n"
                 "    static function void both();\n"
                 "      {n, m} = {32'd22, 32'd23};\n"
                 "      $display(\"%0d %0d\", n, m);\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "endclass\n"
                 "module t;\n"
                 "  byte n = 40;\n"
                 "  Outer::Inner i = new;\n"
                 "  initial begin\n"
                 "    i.run();\n"
                 "    i.both();\n"
                 "    $display(\"%0d %0d %0d\", Outer::n, $unit::n, n);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "10\n11\n12\n13 14\n15 15\n16\n17\n18\n400\n22 23\n22 5 40\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, AClassOfABaseIsNamedThroughEachSubclass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Base;\n"
                       "  class Inner;\n"
                       "    static int cnt = 5;\n"
                       "    int v = 3;\n"
                       "    static function int next(); cnt = cnt + 1; return "
                       "cnt; endfunction\n"
                       "    function int twice(); return v * 2; endfunction\n"
                       "    class Deep; int w = 7; endclass\n"
                       "  endclass\n"
                       "endclass\n"
                       "class Derived extends Base; endclass\n"
                       "class Third extends Derived; endclass\n"
                       "module t;\n"
                       "  Derived::Inner h = new;\n"
                       "  Derived::Inner::Deep d = new;\n"
                       "  Third::Inner k;\n"
                       "  initial begin\n"
                       "    k = new;\n"
                       "    h.v = 4;\n"
                       "    $display(\"%0d %0d %0d\", h.v, h.twice(), d.w);\n"
                       "    $display(\"%0d %0d\", k.v, k.twice());\n"
                       "    Derived::Inner::cnt = 8;\n"
                       "    $display(\"%0d\", Base::Inner::cnt);\n"
                       "    $display(\"%0d\", Third::Inner::next());\n"
                       "    $display(\"%0d\", Derived::Inner::cnt);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4 8 7\n3 6\n8\n9\n9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, AnInheritedClassIsATypeWhereverOneIsNamed) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class Base; class Inner; int v = 3; endclass endclass\n"
                 "class Derived extends Base;\n"
                 "  Inner own;\n"
                 "  function int sum();\n"
                 "    Inner x = new;\n"
                 "    own = new;\n"
                 "    own.v = 9;\n"
                 "    return x.v * 10 + own.v;\n"
                 "  endfunction\n"
                 "endclass\n"
                 "typedef Derived::Inner in_t;\n"
                 "class Child extends Derived::Inner; int w = 8; endclass\n"
                 "class Holder; Derived::Inner p = new; endclass\n"
                 "module t;\n"
                 "  in_t a = new;\n"
                 "  Base::Inner b;\n"
                 "  Derived::Inner c;\n"
                 "  Child k = new;\n"
                 "  Holder o = new;\n"
                 "  Derived d = new;\n"
                 "  function automatic int get(Derived::Inner x);\n"
                 "    return x.v;\n"
                 "  endfunction\n"
                 "  function automatic Derived::Inner built(int v);\n"
                 "    Derived::Inner x = new;\n"
                 "    x.v = v;\n"
                 "    return x;\n"
                 "  endfunction\n"
                 "  initial begin\n"
                 "    b = new;\n"
                 "    c = b;\n"
                 "    c.v = 5;\n"
                 "    $display(\"%0d %0d %0d\", b.v, b == c, get(c));\n"
                 "    b = a;\n"
                 "    $display(\"%0d %0d %0d\", b.v, k.v + k.w, o.p.v);\n"
                 "    c = built(6);\n"
                 "    $display(\"%0d %0d\", c.v, d.sum());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5 1 5\n3 11 3\n6 39\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, ASpecializationNamesTheClassInItsBase) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class Base;\n"
                 "  class Inner; static int cnt = 5; int v = 3; endclass\n"
                 "endclass\n"
                 "class PBase #(int N = 1);\n"
                 "  class Inner;\n"
                 "    static int cnt;\n"
                 "    function int get(); return N; endfunction\n"
                 "  endclass\n"
                 "endclass\n"
                 "class O #(int P = 1) extends Base; endclass\n"
                 "class Q #(int P = 4) extends PBase #(P); endclass\n"
                 "module t;\n"
                 "  O#(2)::Inner h = new;\n"
                 "  Q#(2)::Inner a;\n"
                 "  Q#(3)::Inner b;\n"
                 "  Q#()::Inner c;\n"
                 "  initial begin\n"
                 "    O#(2)::Inner::cnt = 6;\n"
                 "    $display(\"%0d %0d %0d\", h.v, Base::Inner::cnt,\n"
                 "             O#(3)::Inner::cnt);\n"
                 "    a = new; b = new; c = new;\n"
                 "    $display(\"%0d %0d %0d\", a.get(), b.get(), c.get());\n"
                 "    Q#(2)::Inner::cnt = 7;\n"
                 "    $display(\"%0d %0d\", PBase#(2)::Inner::cnt,\n"
                 "             Q#(3)::Inner::cnt);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3 6 6\n2 3 4\n7 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, AnUnimportedClassNamesTheClassInItsBase) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  class PBase;\n"
          "    class Inner;\n"
          "      static int cnt = 5;\n"
          "      int v = 3;\n"
          "      class Deep; int w = 7; endclass\n"
          "    endclass\n"
          "  endclass\n"
          "  class PDerived extends PBase; endclass\n"
          "  PDerived::Inner pv;\n"
          "  function automatic int inside_p();\n"
          "    PDerived::Inner x = new;\n"
          "    return x.v + 10;\n"
          "  endfunction\n"
          "endpackage\n"
          "p::PDerived::Inner uv;\n"
          "module t;\n"
          "  p::PDerived::Inner a;\n"
          "  p::PDerived::Inner::Deep d;\n"
          "  initial begin\n"
          "    p::PDerived::Inner x;\n"
          "    p::pv = new; uv = new; a = new; d = new; x = new;\n"
          "    x.v = 6;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", p::pv.v, uv.v, a.v, d.w,\n"
          "             x.v);\n"
          "    p::PDerived::Inner::cnt = 8;\n"
          "    $display(\"%0d %0d\", p::inside_p(), p::PBase::Inner::cnt);\n"
          "  end\n"
          "endmodule\n",
          f),
      "3 3 3 7 6\n13 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, AnImportedClassNamesTheClassInItsBase) {
  for (const char* const kImport : {"p::*", "p::PDerived"}) {
    SimFixture f;
    EXPECT_EQ(
        RunCapture(std::format("package p;\n"
                               "  class PBase;\n"
                               "    class Inner;\n"
                               "      static int cnt = 5;\n"
                               "      int v = 3;\n"
                               "    endclass\n"
                               "  endclass\n"
                               "  class PDerived extends PBase; endclass\n"
                               "endpackage\n"
                               "module t;\n"
                               "  import {};\n"
                               "  PDerived::Inner h;\n"
                               "  initial begin\n"
                               "    h = new;\n"
                               "    PDerived::Inner::cnt = 8;\n"
                               "    $display(\"%0d %0d\", h.v,\n"
                               "             p::PBase::Inner::cnt);\n"
                               "  end\n"
                               "endmodule\n",
                               kImport),
                   f),
        "3 8\n")
        << kImport;
    EXPECT_FALSE(f.diag.HasErrors()) << kImport;
  }
}

TEST(ClassScopeResolutionSim, LikeNamedClassesEachNameTheirOwnInnerClass) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  class Base; class Inner; static int cnt = 7; endclass\n"
                 "  endclass\n"
                 "  class Derived extends Base; endclass\n"
                 "endpackage\n"
                 "module t;\n"
                 "  class Base; class Inner; static int cnt = 5; endclass\n"
                 "  endclass\n"
                 "  class Derived extends Base; endclass\n"
                 "  initial begin\n"
                 "    $display(\"%0d %0d\", p::Derived::Inner::cnt,\n"
                 "             Derived::Inner::cnt);\n"
                 "    p::Derived::Inner::cnt = 8;\n"
                 "    Derived::Inner::cnt = 6;\n"
                 "    $display(\"%0d %0d\", p::Base::Inner::cnt,\n"
                 "             Base::Inner::cnt);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "7 5\n8 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, ATypeOfASubclassHidesTheBasesNestedClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "class Base;\n"
                "  class Inner; static int s = 5; int v = 3; int o = 1; "
                "endclass\n"
                "endclass\n"
                "class Own extends Base;\n"
                "  class Inner; static int s = 6; int v = 4; endclass\n"
                "endclass\n"
                "class Last extends Own; endclass\n"
                "class Other; static int s = 7; int o = 8; endclass\n"
                "class Another; int o = 9; endclass\n"
                "class Renamed extends Base; typedef Other Inner; endclass\n"
                "class Narrow extends Base; typedef byte Inner; endclass\n"
                "class Given #(type Inner = Other) extends Base;\n"
                "  Inner p;\n"
                "  function new(); p = new; endfunction\n"
                "endclass\n"
                "module t;\n"
                "  Own::Inner o = new;\n"
                "  Last::Inner q = new;\n"
                "  Narrow::Inner n;\n"
                "  Given g = new;\n"
                "  Given#(Another) k = new;\n"
                "  initial begin\n"
                "    $display(\"%0d %0d\", o.v, q.v);\n"
                "    $display(\"%0d %0d %0d\", Own::Inner::s, Last::Inner::s,\n"
                "             Renamed::Inner::s);\n"
                "    $display(\"%0d %0d %0d\", $bits(n), g.p.o, k.p.o);\n"
                "  end\n"
                "endmodule\n",
                f),
            "4 4\n6 6 7\n8 8 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, AClassExtendingItsContainerInheritsItself) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class Outer;\n"
                 "  int v = 2;\n"
                 "  class Inner extends Outer; static int n = 4; endclass\n"
                 "endclass\n"
                 "class A;\n"
                 "  class B extends A; endclass\n"
                 "  class C extends A;\n"
                 "    int z;\n"
                 "    class Deep; int w = 6; endclass\n"
                 "  endclass\n"
                 "endclass\n"
                 "module t;\n"
                 "  Outer::Inner::Inner i = new;\n"
                 "  A::B::C::Deep d = new;\n"
                 "  initial begin\n"
                 "    Outer::Inner::Inner::n = 9;\n"
                 "    $display(\"%0d %0d %0d\", i.v, Outer::Inner::n, d.w);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 9 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, ANettypeResolvesThroughAnInheritedClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Base;\n"
                       "  class Inner;\n"
                       "    static function int res(input int d[]);\n"
                       "      res = 0;\n"
                       "      foreach (d[i]) res += d[i];\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "endclass\n"
                       "class Derived extends Base; endclass\n"
                       "module t;\n"
                       "  nettype int summed with Derived::Inner::res;\n"
                       "  summed w;\n"
                       "  assign w = 3;\n"
                       "  assign w = 4;\n"
                       "  initial #1 $display(\"%0d\", w);\n"
                       "endmodule\n",
                       f),
            "7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, AnEventOfABaseIsNamedThroughItsClass) {
  for (const bool kHidden : {true, false}) {
    const std::string kSrc = std::format(
        "class Base;\n"
        "  event ev;\n"
        "  function void fire(); -> ev; endfunction\n"
        "endclass\n"
        "class Mid extends Base; endclass\n"
        "class D extends Mid;\n"
        "  {}\n"
        "  int base, mid, given, own;\n"
        "  task take(event e); @e given = $time; endtask\n"
        "  task run();\n"
        "    fork\n"
        "      @(Base::ev) base = $time;\n"
        "      @(Mid::ev) mid = $time;\n"
        "      take(Base::ev);\n"
        "      @(ev) own = $time;\n"
        "    join_none\n"
        "    #1 $write(\"%b\", Base::ev.triggered);\n"
        "    fire();\n"
        "    $write(\"%b\", Mid::ev.triggered);\n"
        "    #1 $display(\"%b\", Base::ev.triggered);\n"
        "    -> ev;\n"
        "    #1 $display(\"%0d %0d %0d %0d\", base, mid, given, own);\n"
        "  endtask\n"
        "endclass\n"
        "module t;\n"
        "  D d = new;\n"
        "  initial d.run();\n"
        "endmodule\n",
        kHidden ? "event ev;" : "");
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f),
              std::format("010\n1 1 1 {}\n", kHidden ? 2 : 1))
        << kSrc;
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
  }
}

TEST(ClassScopeResolutionSim, AnEventOfAPackagesOrANestedClassIsNamedByScope) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  class Base;\n"
          "    event ev; static event sv;\n"
          "    function void fire(); -> ev; endfunction\n"
          "    static function void fire_all(); -> sv; endfunction\n"
          "  endclass\n"
          "endpackage\n"
          "class Outer;\n"
          "  class Inner;\n"
          "    static event sv;\n"
          "    static function void fire(); -> sv; endfunction\n"
          "  endclass\n"
          "endclass\n"
          "class D extends p::Base;\n"
          "  event ev;\n"
          "  task run(); @(p::Base::ev) $display(\"base %0d\", $time); "
          "endtask\n"
          "endclass\n"
          "module t;\n"
          "  D d = new;\n"
          "  initial d.run();\n"
          "  initial @(p::Base::sv) $display(\"package %0d\", $time);\n"
          "  initial @(Outer::Inner::sv) $display(\"nested %0d\", $time);\n"
          "  initial begin\n"
          "    #1 d.fire();\n"
          "    #1 p::Base::fire_all();\n"
          "    #1 Outer::Inner::fire();\n"
          "  end\n"
          "endmodule\n",
          f),
      "base 1\npackage 2\nnested 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, AVirtualInterfaceOfABaseIsNamedThroughItsClass) {
  for (const std::string_view kOwn : {"virtual I vif;", ""}) {
    const std::string kSrc = std::format(
        "interface I;\n"
        "  int data; event e;\n"
        "  function void store(int v); data = v; endfunction\n"
        "  function void fire(); -> e; endfunction\n"
        "  task later(int v); #1 data = v; endtask\n"
        "endinterface\n"
        "class Base;\n"
        "  virtual I vif;\n"
        "  function void attach(virtual I v); vif = v; endfunction\n"
        "endclass\n"
        "class Mid extends Base; endclass\n"
        "class D extends Mid;\n"
        "  {}\n"
        "  task run();\n"
        "    Base::vif.data = 3; $write(\"%0d \", Mid::vif.data);\n"
        "    Base::vif.store(4); $write(\"%0d \", Base::vif.data);\n"
        "    Mid::vif.data <= 5; #1 $write(\"%0d \", Base::vif.data);\n"
        "    Base::vif.later(6); $display(\"%0d\", Base::vif.data);\n"
        "    fork @(Base::vif.e) $display(\"e %0d\", $time); join_none\n"
        "    #1 Base::vif.fire();\n"
        "  endtask\n"
        "endclass\n"
        "module t;\n"
        "  I i();\n"
        "  D d = new;\n"
        "  initial begin d.attach(i); d.run(); end\n"
        "endmodule\n",
        kOwn);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), "3 4 5 6\ne 3\n") << kSrc;
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
  }
}

TEST(ClassScopeResolutionSim,
     AVirtualInterfaceOfAPackagesOrANestedClassIsNamedByScope) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface I; int data; endinterface\n"
          "package p;\n"
          "  class Base;\n"
          "    virtual I vif;\n"
          "    function void attach(virtual I v); vif = v; endfunction\n"
          "  endclass\n"
          "endpackage\n"
          "class Outer;\n"
          "  class Inner; static virtual I vif; endclass\n"
          "endclass\n"
          "class D extends p::Base;\n"
          "  virtual I vif;\n"
          "  function int get(); return p::Base::vif.data; endfunction\n"
          "  function void set(int v); p::Base::vif.data = v; endfunction\n"
          "endclass\n"
          "module t;\n"
          "  I a(), b();\n"
          "  D d = new;\n"
          "  initial begin\n"
          "    d.attach(a); Outer::Inner::vif = b;\n"
          "    a.data = 3; b.data = 4;\n"
          "    $display(\"%0d %0d\", d.get(), Outer::Inner::vif.data);\n"
          "    d.set(5); Outer::Inner::vif.data = 6;\n"
          "    $display(\"%0d %0d\", a.data, b.data);\n"
          "  end\n"
          "endmodule\n",
          f),
      "3 4\n5 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, ATypedefOfANestedClassKeepsTheNestedOnesValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class O #(int M = 1);\n"
                       "  class I; typedef logic [4:0] t; endclass\n"
                       "  class G #(int N = 2); typedef logic [N-1:0] t; "
                       "endclass\n"
                       "endclass\n"
                       "module top;\n"
                       "  typedef O#(3)::I A; typedef A::t a_t; a_t a;\n"
                       "  typedef O#(3)::G#(7) B; typedef B::t b_t; b_t b;\n"
                       "  typedef O#(3)::G C; typedef C::t c_t; c_t c;\n"
                       "  typedef B D; typedef D::t d_t; d_t d;\n"
                       "  initial begin\n"
                       "    a = '1; b = '1; c = '1; d = '1;\n"
                       "    $display(\"%0d %0d %0d %0d\", a, b, c, d);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "31 127 3 127\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim, ASpecializationsNestedClassBuildsTheObject) {
  struct Design {
    const char* source;
    const char* output;
  };
  const Design kDesigns[] = {
      {"class O #(int N = 2);\n"
       "  class I;\n"
       "    logic [4:0] v;\n"
       "  endclass\n"
       "endclass\n"
       "module top;\n"
       "  typedef O#(3)::I K;\n"
       "  K o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
  };
  for (const Design& design : kDesigns) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(ClassScopeResolutionSim,
     DISABLED_ATypedefOfItsNestedClassBuildsTheObject) {
  struct Design {
    const char* source;
    const char* output;
  };
  const Design kDesigns[] = {
      {"class O;\n"
       "  class I;\n"
       "    logic [4:0] v;\n"
       "  endclass\n"
       "  typedef I J;\n"
       "endclass\n"
       "module top;\n"
       "  typedef O::J K;\n"
       "  K o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"class O #(int N = 2);\n"
       "  class I;\n"
       "    parameter int P = 5;\n"
       "    typedef logic [P-1:0] T;\n"
       "    T v;\n"
       "  endclass\n"
       "  typedef I J;\n"
       "endclass\n"
       "module top;\n"
       "  typedef O#(3)::J K;\n"
       "  K o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"class O;\n"
       "  class I;\n"
       "    logic [4:0] v = 5;\n"
       "  endclass\n"
       "  typedef I J;\n"
       "endclass\n"
       "module top;\n"
       "  O::J o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n",
       "5\n"},
  };
  for (const Design& design : kDesigns) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

}  // namespace
