#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(TypedefNamedLikeAClassImportSim, AnImportNamesThePackagesTypedef) {
  ExpectOutput(R"(class T;
endclass
package p;
  typedef int T;
endpackage
package q;
  typedef byte unsigned T;
endpackage
package r;
  import p::T;
  export p::T;
endpackage
module named;
  import p::T;
  T v = 300;
  initial #1 $display("%0d %0d", v, $bits(v));
endmodule
module wild;
  import q::*;
  T v = 300;
  initial #2 $display("%0d %0d", v, $bits(v));
endmodule
module nearer;
  import p::*;
  if (1) begin : g
    import q::T;
    T v = 300;
    initial #3 $display("%0d %0d", v, $bits(v));
  end
  T v = 300;
  initial #4 $display("%0d %0d", v, $bits(T));
endmodule
module handed_on;
  import p::T;
  import r::T;
  T v = 303;
  initial #5 $display("%0d", v);
endmodule
module top;
  named a ();
  wild b ();
  nearer c ();
  handed_on d ();
endmodule
)",
               "300 32\n44 8\n44 8\n300 32\n303\n");
}

TEST(TypedefNamedLikeAClassImportSim, AGenerateBlockImportsATypedefAndAClass) {
  ExpectOutput(R"(package p;
  class t;
    int q = 4;
  endclass
  typedef byte w;
  nettype logic [3:0] nt;
endpackage
module other;
  typedef int t;
  typedef int nt;
endmodule
module top;
  if (1) begin : a
    import p::*;
    t o = new;
    w v = 300;
    nt n;
    assign n = 21;
    initial #1 $display("%0d %0d %0d", o.q, v, n);
  end
  if (1) begin : b
    import p::t;
    t o = new;
    initial #2 $display("%0d", o.q);
  end
  if (1) begin : c
    import std::*;
    process h;
    initial #3 begin
      h = process::self();
      $display("%0d", h != null);
    end
  end
endmodule
package z;
  class w;
  endclass
  class nt;
  endclass
endpackage
)",
               "4 44 5\n4\n1\n");
}

TEST(MemberBesideAPackagesVariable, ANameOfAnotherThingIsNotTakenForIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct packed {logic hi, lo;} two;
  two s, x;
endpackage
module leaf;
  logic v = 1;
endmodule
module low;
  initial #1 $display("%b", y.v);
endmodule
module t;
  import p::*;
  typedef struct packed {logic a, b;} three;
  three m = 2'b10;
  three arr[2] = '{2'b10, 2'b10};
  logic clk;
  leaf x();
  leaf y();
  low k();
  initial #2 $display("%b %0d", x.v, arr.sum(s) with (int'(s.a)));
  covergroup cg(ref three s) @(posedge clk);
    coverpoint s.a;
  endgroup
  property q;
    three s;
    @(posedge clk) (1, s = m) |-> s.a;
  endproperty
  assert property (q);
endmodule
p::two y;
)",
                       f),
            "1\n1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberBesideAPackagesVariable, APropertyOfABaseGivenAsATypeIsFound) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct packed {logic hi, lo;} two;
  two s;
endpackage
class B;
  struct packed {logic a, b;} s;
endclass
module t;
  import p::*;
  class C #(type T = B) extends T;
    function logic f();
      s.a = 1;
      return s.a;
    endfunction
  endclass
  C c = new;
  initial #1 $display("%b", c.f());
endmodule
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VariableOutsideModules, TheirElementsAreWrittenApart) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  logic [1:0] v;
  logic w;
endpackage
package q;
  logic w;
endpackage
logic [1:0] x;
module low;
  logic w;
  assign p::v[1] = 1;
  assign x[0] = 1;
  assign w = 0;
  initial #1 $write("%b ", w);
endmodule
module t;
  low m();
  assign p::v[0] = 0;
  assign x[1] = 0;
  assign p::w = 1;
  assign q::w = 0;
  initial #2 $display("%b %b %b %b", p::v, x, p::w, q::w);
endmodule
)",
                       f),
            "0 10 01 1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NameBoundToALet, MeansTheLetOfTheNearestScopeThatDeclaresItAbove) {
  ExpectOutput(R"(module t;
  int x;
  if (1) begin : a
    let l = 5;
    if (1) begin : n
      initial x = l;
      int l;
    end
  end
  if (1) begin : b
    let l = 6;
  end
  initial begin
    let l = 7;
    begin
      automatic int y = l;
      int l;
      l = y + 1;
      #1 $display("%0d %0d %0d", x, y, l);
    end
  end
endmodule
)",
               "5 7 8\n");
}

TEST(NameBoundToASequence, IsEvaluatedAboveALocalVariable) {
  ExpectOutput(R"(module t;
  logic clk = 0, a = 1;
  int x, y;
  sequence s;
    a;
  endsequence
  property p;
    a;
  endproperty
  if (1) begin : g
    assert property (@(posedge clk) s) x = 1;
    assert property (@(posedge clk) p) y = 1;
    logic s = 0, p = 0;
  end
  initial begin
    #1 clk = 1;
    #1 $display("%0d %0d", x, y);
  end
endmodule
)",
               "1 1\n");
}

TEST(NameBoundToASequence, IsWaitedForAboveALocalVariable) {
  ExpectOutput(R"(module t;
  logic clk = 0, a = 1;
  sequence s;
    @(posedge clk) a;
  endsequence
  if (1) begin : g
    always @(s) $display("%0d", $time);
    logic s = 0;
  end
  initial #5 clk = 1;
endmodule
)",
               "5\n");
}

TEST(NameBoundToASequence, GivesWayToAVariableAboveTheEventControl) {
  ExpectOutput(R"(module t;
  logic clk = 0, a = 1;
  sequence s;
    @(posedge clk) a;
  endsequence
  if (1) begin : g
    logic s = 0;
    always @(s) $display("%0d", $time);
    initial #7 s = 1;
  end
  initial #5 clk = 1;
endmodule
)",
               "7\n");
}

TEST(NameBoundToASequence, GivesWayToTheVariablesOfAProcedure) {
  ExpectOutput(R"(module t;
  logic clk = 0, a = 1;
  sequence s;
    @(posedge clk) a;
  endsequence
  task wait_for(logic s);
    fork
      #8 s = 1;
    join_none
    @(s) $display("argument %0d", $time);
  endtask
  initial begin
    static logic s = 0;
    fork
      #6 s = 1;
    join_none
    @(s) $display("block %0d", $time);
  end
  initial begin
    static logic s = 0;
    fork
      #7 s = 1;
    join_none
    begin
      @(s) $display("outer block %0d", $time);
    end
  end
  initial wait_for(0);
  initial begin
    for (int s = 0; s < 1;) begin
      fork
        #9 s = 1;
      join_none
      @(s) $display("header %0d", $time);
    end
  end
  initial begin
    begin
      static logic s = 0;
    end
    @(s) $display("sequence %0d", $time);
  end
  initial #5 clk = 1;
endmodule
)",
               "sequence 5\n"
               "block 6\n"
               "outer block 7\n"
               "argument 8\n"
               "header 9\n");
}

TEST(NameBoundToASequence, GivesWayToAVariableOfTheUnitOrOfAnImport) {
  ExpectOutput(R"(package p;
  logic s = 0;
endpackage
logic s = 0;
module t;
  logic clk = 0, a = 1;
  int always_at, block_at;
  sequence s;
    @(posedge clk) a;
  endsequence
  always @($unit::s) always_at = $time;
  if (1) begin : g
    always @($unit::s) block_at = $time;
  end
  initial @($unit::s) $display("unit %0d", $time);
  initial begin
    import p::s;
    @(s) $display("import %0d", $time);
  end
  initial begin
    #6 $unit::s = 1;
    #1 p::s = 1;
    #1 $display("always %0d %0d", always_at, block_at);
  end
  initial #5 clk = 1;
endmodule
)",
               "unit 6\nimport 7\nalways 6 6\n");
}

TEST(NameBoundToASequence, DISABLED_ResumesAnInitialProcedureOfAGenerateBlock) {
  ExpectOutput(R"(module t;
  logic clk = 0, a = 1;
  sequence s;
    @(posedge clk) a;
  endsequence
  if (1) begin : g
    initial @(s) $display("%0d", $time);
    logic s = 0;
  end
  initial #5 clk = 1;
endmodule
)",
               "5\n");
}

TEST(NameBoundToALet, MeansTheLetOfItsOwnGenerateBlock) {
  ExpectOutput(R"(module t;
  int x, y;
  if (1) begin : a
    let l = 5;
    initial x = l;
  end
  if (1) begin : b
    let l = 6;
    initial y = l;
  end
  initial #1 $display("%0d %0d", x, y);
endmodule
)",
               "5 6\n");
}

TEST(NameBoundToALet, MeansTheLetOfItsOwnGenerateBlockWithAnArgument) {
  ExpectOutput(R"(module t;
  int x, y;
  if (1) begin : a
    let f(v) = v + 1;
    initial x = f(10);
  end
  if (1) begin : b
    let f(v) = v + 2;
    initial y = f(10);
  end
  initial #1 $display("%0d %0d", x, y);
endmodule
)",
               "11 12\n");
}

TEST(NameBoundToALet, MeansTheLetOfTheModuleOutsideABlockWithItsOwn) {
  ExpectOutput(R"(module t;
  int x, y;
  let l = 5;
  if (1) begin : a
    let l = 6;
    initial x = l;
  end
  initial y = l;
  initial #1 $display("%0d %0d", x, y);
endmodule
)",
               "6 5\n");
}

TEST(NameBoundToALet, MeansTheLetOfTheModuleAboveALaterOne) {
  ExpectOutput(R"(module t;
  int x;
  let l = 5;
  if (1) begin : g
    initial x = l;
    let l = 6;
  end
  initial #1 $display("%0d", x);
endmodule
)",
               "5\n");
}

TEST(NameBoundToALet, MeansTheLetOfTheOuterBlockAboveALaterOne) {
  ExpectOutput(R"(module t;
  initial begin
    let l = 5;
    begin
      automatic int y = l;
      let l = 6;
      $display("%0d %0d", y, l);
    end
  end
endmodule
)",
               "5 6\n");
}

TEST(NameBoundToALet, MeansTheLetOfAPackageOrOfTheUnitAboveALocalVariable) {
  ExpectOutput(R"(package p;
  let l = 5;
endpackage
package q;
  let k = 6;
endpackage
let u = 4;
module t;
  import p::*;
  import q::k;
  int x, y, z;
  if (1) begin : g
    initial begin
      x = l;
      y = k;
      z = u;
    end
    int l, k, u;
  end
  initial #1 $display("%0d %0d %0d", x, y, z);
endmodule
)",
               "5 6 4\n");
}

TEST(NameBoundToALet, MeansTheLetOfTheUnitAfterTheUnitsScope) {
  ExpectOutput(R"(let l = 4;
module t;
  let l = 5;
  initial $display("%0d %0d", $unit::l, l);
endmodule
)",
               "4 5\n");
}

TEST(NameBoundToALet, HidesAVariableOfTheModule) {
  ExpectOutput(R"(module t;
  int l = 1, k = 2;
  if (1) begin : g
    let l = 3;
    let m = 4;
    initial begin
      let k = 5;
      $display("%0d %0d %0d", l, m, k);
    end
  end
  int m = 6;
endmodule
)",
               "3 4 5\n");
}

TEST(NameBoundToALet, HidesAVariableOfTheUnitAndOneBeyondAnImport) {
  ExpectOutput(R"(int l = 1;
package p;
  let m = 4;
endpackage
module t;
  let l = 3;
  int m = 2;
  if (1) begin : g
    import p::m;
    initial $display("%0d %0d", l, m);
  end
endmodule
)",
               "3 4\n");
}

TEST(BodyOfALet, ReachesAnotherLetOfItsName) {
  ExpectOutput(R"(module t;
  let l = 5;
  let m = l;
  if (1) begin : g
    let l = m + 1;
    initial $display("%0d %0d", m, l);
  end
endmodule
)",
               "5 6\n");
}

TEST(BodyOfALet, ReadsTheVariablesItsDeclarationSees) {
  ExpectOutput(R"(module t;
  int a = 1, x, y, z;
  let l = a;
  let f(v) = a * 10 + v;
  if (1) begin : g
    int a = 2;
    let k = a;
    initial #1 begin
      x = l;
      y = f(a);
    end
    if (1) begin : n
      int a = 3;
      initial #1 z = k;
    end
  end
  initial #2 $display("%0d %0d %0d", x, y, z);
endmodule
)",
               "1 12 2\n");
}

TEST(BodyOfALet, ReadsItsPackageItsUnitOrItsModule) {
  ExpectOutput(R"(package p;
  int w = 3;
  let l = w;
endpackage
int u = 4;
let m = u;
module t;
  import p::l;
  int w = 5, u = 6, n = 7;
  let k = n;
  class C;
    int n = 8;
    function int get();
      return k;
    endfunction
  endclass
  C c;
  initial begin
    c = new;
    $display("%0d %0d %0d", l, m, c.get());
  end
endmodule
)",
               "3 4 7\n");
}

TEST(BodyOfALet, ReadsTheVariableOfTheBlockThatDeclaresIt) {
  ExpectOutput(R"(module t;
  initial begin
    automatic int a = 1;
    let l = a;
    let f(v) = a * 10 + v;
    begin
      automatic int a = 2;
      $display("%0d %0d", l, f(a));
    end
  end
endmodule
)",
               "1 12\n");
}

TEST(DefaultOfALetsFormal, StandsForAnActualLeftOutBetweenTheCommas) {
  ExpectOutput(R"(module t;
  let pick(x = 2, y = 4) = x * 10 + y;
  initial $display("%0d %0d %0d", pick(, 5), pick(3,), pick(,));
endmodule
)",
               "25 34 24\n");
}

TEST(DefaultOfALetsFormal, ReadsTheVariableOfTheBlockThatDeclaresTheLet) {
  ExpectOutput(R"(module t;
  initial begin
    automatic int a = 4;
    let l(v = a) = v;
    begin
      automatic int a = 6;
      $display("%0d %0d", l(), l(a));
    end
  end
endmodule
)",
               "4 6\n");
}

TEST(NameBoundToALet, TakesTheDefaultsWithoutParentheses) {
  ExpectOutput(R"(module t;
  int x;
  let l(a = 5) = a;
  initial begin
    x = l;
    $display("%0d %0d", x, l + 1);
  end
endmodule
)",
               "5 6\n");
}

TEST(NameBoundToALet, GivesWayToAMemberOfTheClassInAMethod) {
  ExpectOutput(R"(let u = 5;
module t;
  let l = 5;
  let s = 5;
  let w(a = 5) = a;
  let f(a) = a;
  let p = 5;
  let b = 5;
  let m = 5;
  class C #(int p = 6);
    int l = 1;
    static int s = 2;
    int w = 3;
    int f = 4;
    int b = 9;
    int u = 7;
    function void show();
      $display("%0d %0d %0d %0d", l, s, w, f);
      $display("%0d %0d %0d", u, p, m);
    endfunction
    function void show_own();
      let b = 8;
      $display("%0d", b);
    endfunction
  endclass
  initial begin
    C #() c;
    c = new;
    c.show();
    c.show_own();
  end
endmodule
)",
               "1 2 3 4\n7 6 5\n8\n");
}

}  // namespace
