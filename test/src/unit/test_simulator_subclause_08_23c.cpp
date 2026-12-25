#include <gtest/gtest.h>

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

}  // namespace
