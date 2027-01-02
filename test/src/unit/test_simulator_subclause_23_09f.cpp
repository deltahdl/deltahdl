#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(VariableHidingAnArraySim, AQueueOrAStringIsItself) {
  ExpectOutput(R"(module t;
  byte o [4] = '{1, 2, 3, 4};
  if (1) begin : g
    int o [$];
    initial begin
      o.push_back(7);
      o.push_back(8);
      #1 $display("%0d %0d %0d", $size(o), o[0], o[1]);
    end
  end
  initial #2 $display("%0d %0d %0d %0d %0d", $size(o), o[0], o[1], o[2], o[3]);
endmodule
)",
               "2 7 8\n4 1 2 3 4\n");
  ExpectOutput(R"(module t;
  byte o [2] = '{"a", "b"};
  if (1) begin : g
    string o = "abc";
    initial #1 $display("%0d %s", o.len(), o[1]);
  end
  initial #2 $display("%0d %0d", o[0], o[1]);
endmodule
)",
               "3 b\n97 98\n");
}

TEST(VariableHidingAnArraySim, DISABLED_OfAGenerateBlockIsQueriedAsItself) {
  ExpectOutput(R"(module t;
  logic [7:0] o [4];
  if (1) begin : g
    int o = 6;
    initial #1 $display("%0d %0d %0d %0d %0d", $size(o), $left(o), $right(o),
                        $dimensions(o), $unpacked_dimensions(o));
  end
  initial #2 $display("%0d %0d %0d %0d %0d", $size(o), $left(o), $right(o),
                      $dimensions(o), $unpacked_dimensions(o));
endmodule
)",
               "32 31 0 1 0\n4 0 3 2 1\n");
}

TEST(VariableHidingAnArraySim, DISABLED_OfAGenerateBlockGivesAndTakesItsBits) {
  ExpectOutput(R"(module t;
  logic [7:0] o [4] = '{1, 2, 3, 4};
  if (1) begin : g
    int o = 6;
    initial begin
      #1 $display("%b %b", o[2], o[0]);
      o[0] = 1;
      $display("%0d", o + 0);
    end
  end
  initial #2 $display("%0d %0d %0d %0d", o[0], o[1], o[2], o[3]);
endmodule
)",
               "1 0\n7\n1 2 3 4\n");
  ExpectOutput(R"(module t;
  int o [$] = '{1, 2, 3};
  if (1) begin : g
    int o = 6;
    initial begin
      #1 $display("%0d %b %b", $size(o), o[2], o[0]);
      o[0] = 1;
      $display("%0d", o + 0);
    end
  end
  initial #2 $display("%0d %0d %0d %0d", o.size(), o[0], o[1], o[2]);
endmodule
)",
               "32 1 0\n7\n3 1 2 3\n");
  ExpectOutput(R"(module t;
  int o [] = '{1, 2, 3};
  if (1) begin : g
    int o = 6;
    initial begin
      #1 $display("%0d %b %b", $size(o), o[2], o[0]);
      o[0] = 1;
      $display("%0d", o + 0);
    end
  end
  initial #2 $display("%0d %0d %0d %0d", o.size(), o[0], o[1], o[2]);
endmodule
)",
               "32 1 0\n7\n3 1 2 3\n");
  ExpectOutput(R"(module t;
  int o [int] = '{5: 9};
  if (1) begin : g
    int o = 6;
    initial begin
      #1 $display("%0d %b %b", $size(o), o[2], o[0]);
      o[0] = 1;
      $display("%0d", o + 0);
    end
  end
  initial #2 $display("%0d %0d", o.num(), o[5]);
endmodule
)",
               "32 1 0\n7\n1 9\n");
}

TEST(VariableHidingAnArraySim, DISABLED_LeavesTheModulesQueueAlone) {
  ExpectOutput(R"(module t;
  int o [$] = '{1, 2};
  if (1) begin : g
    byte o [3];
    initial begin
      o = '{7, 8, 9};
      #1 $display("%0d %0d %0d %0d %0d", $size(o), $bits(o), o[0], o[1], o[2]);
    end
  end
  initial #2 $display("%0d %0d %0d", o.size(), o[0], o[1]);
endmodule
)",
               "3 24 7 8 9\n2 1 2\n");
}

TEST(VariableHidingAnArraySim,
     DISABLED_IsReadFromABlockInsideItsOwnAndInALoop) {
  ExpectOutput(R"(module t;
  logic [7:0] o [4];
  if (1) begin : g
    int o = 6;
    if (1) begin : h
      initial begin
        #1 $display("%0d %b", $size(o), o[1]);
        o[0] = 1;
      end
    end
    initial #2 $display("%0d", o + 0);
  end
endmodule
)",
               "32 1\n7\n");
  ExpectOutput(R"(module t;
  logic [7:0] o [2] = '{1, 2};
  for (genvar i = 0; i < 2; i++) begin : g
    int o = 4 + i;
    initial #(i + 1) $display("%b %b", o[0], o[2]);
  end
  initial #3 $display("%0d %0d", o[0], o[1]);
endmodule
)",
               "0 1\n1 1\n1 2\n");
}

TEST(VariableHidingAnArraySim,
     DISABLED_OfAProcedureOrASubroutineGivesAndTakesItsBits) {
  ExpectOutput(R"(module t;
  int o [$] = '{1, 2};
  initial begin : b
    int o;
    o = 6;
    #1 $display("%0d %b", $size(o), o[1]);
    o[0] = 1;
    $display("%0d", o + 0);
  end
  initial #2 $display("%0d %0d %0d", o.size(), o[0], o[1]);
endmodule
)",
               "32 1\n7\n2 1 2\n");
  ExpectOutput(R"(module t;
  int o [int] = '{5: 9};
  function automatic int f(int o);
    o[0] = 1;
    return $size(o) + o[0];
  endfunction
  initial begin
    #1 $display("%0d", f(6));
    $display("%0d %0d", o.num(), o[5]);
  end
endmodule
)",
               "33\n1 9\n");
}

TEST(TypeHiddenByAVariableSim, IsReadAboveTheVariable) {
  ExpectOutput(R"(typedef shortint UT;
package pk;
  typedef shortint PT;
endpackage
module head #(parameter type HT = shortint);
  if (1) begin : g
    localparam int K = $bits(HT);
    int HT = 3;
    initial #3 $display("header %0d %0d", K, HT);
  end
endmodule
module t;
  import pk::PT;
  typedef shortint T;
  class C; int q; endclass
  localparam type L = shortint;
  if (1) begin : g
    localparam int K = $bits(T);
    localparam int M = $bits(UT);
    localparam int N = $bits(PT);
    localparam int O = $bits(L);
    initial #1 $display("above %0d %0d %0d %0d %0d %h", K, M, N, O, $bits(T),
        T'(32'habcdef));
    int T = 3;
    int UT = 4;
    int PT = 5;
    int L = 6;
    initial #2 $display("below %0d %0d %0d %0d", T, UT, PT, L);
  end
  if (1) begin : h
    typedef byte Q;
    if (1) begin : i
      localparam int K = $bits(Q);
      int Q = 7;
      initial #4 $display("block %0d %0d", K, Q);
    end
  end
  initial begin : p
    typedef byte R;
    begin : inner
      automatic int k = $bits(R);
      int R;
      R = 8;
      #5 $display("procedure %0d %0d", k, R);
    end
  end
  head x();
endmodule
)",
               "above 16 16 16 16 16 cdef\nbelow 3 4 5 6\nheader 16 3\n"
               "block 8 7\nprocedure 8 8\n");
  ExpectOutput(R"(module t;
  localparam type L = byte;
  if (1) begin : h
    initial #3 $display("above %0d", $bits(L));
    int L = 4;
  end
endmodule
)",
               "above 8\n");
  ExpectOutput(R"(module t;
  localparam type L = byte;
  if (1) begin : h
    initial #3 $display("above %0d", $bits(L));
    int K = 4;
  end
endmodule
)",
               "above 8\n");
  ExpectOutput(R"(module t;
  localparam type L = byte;
  L v;
  if (1) begin : h
    int L = 4;
  end
  initial #3 $display("module %0d %0d", $bits(L), $bits(v));
endmodule
)",
               "module 8 8\n");
  ExpectOutput(R"(typedef byte UT;
package pk;
  typedef byte PT;
endpackage
module t;
  import pk::PT;
  typedef logic [7:0] T;
  if (1) begin : g
    initial #1 $display("size %0d %0d %0d %0d", $size(T), $left(T),
                        $dimensions(T), $unpacked_dimensions(T));
    int T = 3;
    int PT = 4;
    int UT = 5;
    initial #6 $display("own %0d %s %0d", $size(T), $typename(T), T);
    initial #7 $display("own %0d %s %0d", $size(PT), $typename(PT), PT);
    initial #8 $display("own %0d %s %0d", $size(UT), $typename(UT), UT);
  end
endmodule
)",
               "size 8 7 1 0\nown 32 int 3\nown 32 int 4\nown 32 int 5\n");
}

TEST(TypeHiddenByAVariableSim, MayComeFromAPackage) {
  ExpectOutput(R"(package pk;
  localparam type T = byte;
endpackage
module a;
  import pk::*;
  if (1) begin : g
    localparam int K = $bits(T);
    initial #1 $display("wild %0d %0d %s", K, $bits(T), $typename(T));
    int T = 3;
    initial #2 $display("%0d", T);
  end
endmodule
module b;
  import pk::T;
  if (1) begin : g
    localparam int K = $bits(T);
    initial #3 $display("named %0d %0d %s", K, $bits(T), $typename(T));
    int T = 3;
    initial #4 $display("%0d", T);
  end
endmodule
module c;
  if (1) begin : o
    localparam type T = byte;
    if (1) begin : g
      localparam int K = $bits(T);
      initial #5 $display("block %0d %0d %0d", K, $bits(T), $size(T));
      int T = 3;
      initial #6 $display("%0d", T);
    end
  end
endmodule
module t;
  a x();
  b y();
  c z();
endmodule
)",
               "wild 8 8 byte\n3\nnamed 8 8 byte\n3\nblock 8 8 8\n3\n");
}

TEST(TypeHiddenByAVariableSim, DISABLED_BitsOfTheVariableAreItsOwn) {
  ExpectOutput(R"(module t;
  typedef byte T;
  if (1) begin : g
    localparam int K = $bits(T);
    initial #1 $display("%0d %0d %h", K, $bits(T), T'(16'hffff));
    int T = 3;
    initial #2 $display("%0d %0d", T, $bits(T));
  end
endmodule
)",
               "8 8 ff\n3 32\n");
  ExpectOutput(R"(module t;
  typedef byte T;
  logic clk = 0;
  if (1) begin : g
    logic [$bits(T)-1:0] v;
    localparam int K = $bits(T) + $size(T) + $left(T);
    var type(T) u;
    if ($bits(T) == 8) begin : yes
      initial #1 $display("cond");
    end
    initial begin
      automatic string s = $typename(T);
      assert ($bits(T) == 8) else $display("wrong");
      if ($bits(T) == 8) #2 $display("if %0d %0d %s", $bits(v), K, s);
      $display("typ %0d %0d", $bits(u), $bits(type(T)));
    end
    assert property (@(posedge clk) $bits(T) == 8) else $display("bad");
    function automatic int f();
      return $bits(T);
    endfunction
    initial #3 $display("func %0d", f());
    int T = 3;
    initial #4 $display("own %0d %0d", T, $bits(T));
  end
  initial #5 clk = 1;
  initial #9 $finish(0);
endmodule
)",
               "cond\nif 8 23 byte\ntyp 8 8\nfunc 8\nown 3 32\n");
}

TEST(TypeHiddenByAVariableSim, DISABLED_AQueryBelowTheVariableDescribesIt) {
  ExpectOutput(R"(typedef byte UT;
module t;
  if (1) begin : g
    initial #1 $display("unit %0d %s %0d", $size(UT), $typename(UT), $bits(UT));
    int UT = 5;
    initial #2 $display("own %0d", UT);
  end
endmodule
)",
               "unit 8 byte 8\nown 5\n");
  ExpectOutput(R"(typedef byte UT;
package pk;
  typedef byte PT;
  typedef shortint VT;
endpackage
module t;
  import pk::*;
  typedef shortint T;
  if (1) begin : g
    initial #1 $display("plain %0d %s, %0d %s, %0d %s, %0d %s", $size(T),
                        $typename(T), $size(PT), $typename(PT), $size(UT),
                        $typename(UT), $size(VT), $typename(VT));
  end
  if (1) begin : h
    initial #2 $display("above %0d %s, %0d %s, %0d %s, %0d %s", $size(T),
                        $typename(T), $size(PT), $typename(PT), $size(UT),
                        $typename(UT), $size(VT), $typename(VT));
    typedef int T;
    typedef int PT;
    typedef int UT;
    typedef int VT;
    initial #3 $display("below %0d %s, %0d %s, %0d %s, %0d %s", $size(T),
                        $typename(T), $size(PT), $typename(PT), $size(UT),
                        $typename(UT), $size(VT), $typename(VT));
  end
endmodule
)",
               "plain 16 shortint, 8 byte, 8 byte, 16 shortint\n"
               "above 16 shortint, 8 byte, 8 byte, 16 shortint\n"
               "below 32 int, 32 int, 32 int, 32 int\n");
  ExpectOutput(R"(package p;
  localparam type P = shortint;
  parameter type W = longint;
endpackage
localparam type U = byte;
module t;
  import p::*;
  if (1) begin : a
    initial #1 $display("pkg %0d %0d %0d %s", $bits(P), $size(P), $bits(W),
        $typename(P));
    int P = 3;
    int W = 4;
    initial #2 $display("own %0d %0d", P, W);
  end
  if (1) begin : b
    initial #3 $display("unit %0d %0d %s", $bits(U), $size(U), $typename(U));
    int U = 5;
    initial #4 $display("own %0d", U);
  end
  if (1) begin : c
    localparam type B = byte;
    if (1) begin : d
      initial #5 $display("block %0d %0d %s", $bits(B), $size(B), $typename(B));
      int B = 6;
      initial #6 $display("own %0d", B);
    end
  end
endmodule
)",
               "pkg 16 16 64 shortint\nown 3 4\nunit 8 8 byte\nown 5\n"
               "block 8 8 byte\nown 6\n");
}

TEST(TypeHiddenByAVariableSim, DISABLED_TypenameNamesTheTypeOfAParameter) {
  ExpectOutput(R"(module m #(parameter type T = shortint);
  localparam type L = longint;
  typedef byte D;
  initial #1 $display("module %s|%s|%s", $typename(T), $typename(L),
      $typename(D));
  if (1) begin : g
    initial #2 $display("block %s|%s|%s", $typename(T), $typename(L),
        $typename(D));
  end
  if (1) begin : h
    initial #3 $display("above %s|%s|%s", $typename(T), $typename(L),
        $typename(D));
    int T, L, D;
  end
  localparam string S = $typename(T);
  initial #4 $display("constant %s", S);
endmodule
module t;
  m #(.T(byte)) x();
endmodule
)",
               "module byte|longint|byte\nblock byte|longint|byte\n"
               "above byte|longint|byte\nconstant byte\n");
  ExpectOutput(R"(module m #(parameter type T = shortint, parameter int D = 0);
  localparam type L = byte;
  initial #(D + 1) $display("module %0d %0d", $bits(T), $bits(L));
  if (1) begin : g
    initial #(D + 2) $display("block %0d %0d", $bits(T), $bits(L));
  end
  if (1) begin : h
    initial #(D + 3) $display("above %0d %0d %0d %s", $bits(T), $bits(L),
        $size(T), $typename(T));
    int T = 3;
    int L = 4;
    initial #(D + 4) $display("own %0d %0d", T, L);
  end
endmodule
module t;
  m #(.T(byte)) x();
  m #(.T(longint), .D(10)) y();
endmodule
)",
               "module 8 8\nblock 8 8\nabove 8 8 8 byte\nown 3 4\nmodule 64 8\n"
               "block 64 8\nabove 64 8 64 longint\nown 3 4\n");
}

TEST(NameLikeThatOfABlocksMember, DISABLED_AVariableOfTheModuleIsAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  int g_x = 5;
  if (1) begin : g
    int x = 6;
    initial $display("%0d %0d", x, g_x);
  end
endmodule
)",
                       f),
            "6 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NameLikeThatOfABlocksMember,
     DISABLED_AVariableBesideALoopsBlockIsAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  int g_0_x = 5;
  for (genvar k = 0; k < 1; k++) begin : g
    int x = 6;
    initial $display("%0d %0d", x, g_0_x);
  end
endmodule
)",
                       f),
            "6 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NameLikeThatOfABlocksMember, DISABLED_AFunctionOfTheModuleIsAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  function int h_f();
    return 1;
  endfunction
  if (1) begin : h
    function int f();
      return 2;
    endfunction
    initial $display("%0d %0d", f(), h_f());
  end
endmodule
)",
                       f),
            "2 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NameLikeThatOfABlocksMember, DISABLED_ThatOfAnotherBlocksMemberIsAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  if (1) begin : a_b
    int c = 1;
    initial #1 $display("%0d", c);
  end
  if (1) begin : a
    int b_c = 2;
    initial #2 $display("%0d", b_c);
  end
endmodule
)",
                       f),
            "1\n2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
