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

TEST(ArrayParameterSim, AnotherConstantReadsItsElement) {
  ExpectOutput(R"(module top;
  parameter int MI [int] = '{3: 8, -1: 2};
  localparam int ML = MI[3];
  if (1) begin : g
    parameter int AI [int] = '{3: 8, -1: 2};
    localparam int L = AI[3];
    localparam int F [2] = '{4, 5};
    localparam int LF = F[1];
    initial $display("%0d %0d %0d | %0d", L, AI[3], LF, ML);
  end
endmodule
)",
               "8 8 5 | 8\n");
}

TEST(ArrayParameterSim, AnOverrideReadsTheNamesOfTheBlockThatGivesIt) {
  ExpectOutput(
      R"(module c #(parameter logic [7:0] A [2] = '{0, 0}, parameter int N = 0,
           parameter int D = 0);
  initial #D $display("%m %0d %0d N %0d", A[0], A[1], N);
endmodule
module t;
  typedef logic [3:0] w_t;
  for (genvar i = 4; i <= 8; i += 4) begin : g
    localparam int K = i + 1;
    typedef logic [i-1:0] w_t;
    c #(.A('{K, 2}), .N(K), .D(i)) k();
    c #(.A('{w_t: 9, default: 1}), .D(i + 1)) u();
    c #(.D(i + 2)) d();
  end
endmodule
)",
      "t.g[4].k 5 2 N 5\nt.g[4].u 1 1 N 0\nt.g[4].d 0 0 N 0\nt.g[8].k 9 2 N "
      "9\nt.g[8].u 9 9 N 0\nt.g[8].d 0 0 N 0\n");
}

TEST(ArrayParameterSim, AClassParameterReadsAnElementOfAnEarlierOne) {
  ExpectOutput(
      R"(class H #(parameter int A [2] = '{1, 2}, parameter int X = A[1]);
  static function int sx(); return X; endfunction
  function int ix(); return X; endfunction
endclass
module t;
  H#() h;
  initial begin
    h = new;
    $display("%0d %0d %0d", H#()::sx(), h.ix(), H#('{7, 8})::sx());
  end
endmodule
)",
      "2 2 8\n");
  ExpectOutput(
      R"(class H #(parameter int A [2] = '{1, 2}, parameter int X = A[1]);
  localparam int L [2] = A;
  static int sv = A[1];
  static function int sx(); return X; endfunction
  function int ix(); return X; endfunction
endclass
module t;
  H#() h;
  initial begin
    h = new;
    $display("%0d %0d %0d", H#()::sx(), h.ix(), H#('{7, 8})::sx());
    $display("%0d %0d", H#()::L[1], H#()::sv);
  end
endmodule
)",
      "2 2 8\n2 2\n");
}

TEST(ArrayParameterSim, DISABLED_AnElementSizesAClassProperty) {
  ExpectOutput(
      R"(class F; parameter int BA [2] = '{3, 5}; int fx [BA[0]]; endclass
module t;
  F f;
  initial begin f = new; $display("%0d", $size(f.fx)); end
endmodule
)",
      "3\n");
}

TEST(ArrayParameterSim, DISABLED_AModulesConstantIsGivenToAClass) {
  ExpectOutput(
      R"(class C #(parameter int A [2] = '{1, 2}); static function int s();
  return A[1]; endfunction endclass
module t; localparam int MA [2] = '{11, 12};
initial $display("%0d", C#(.A(MA))::s()); C#(MA) c;
endmodule
)",
      "12\n");
}

TEST(ArrayParameterSim, DISABLED_ADerivedClassGivesItsArrayToItsBase) {
  ExpectOutput(R"(class B #(parameter int A [2] = '{1, 2});
  static function int s(); return A[1]; endfunction
  function int i(); return A[1]; endfunction
endclass
class E #(parameter int EA [2] = '{5, 6}) extends B#(EA); endclass
module t;
  E#() e;
  initial begin e = new; $display("%0d %0d", E#()::s(), e.i()); end
endmodule
)",
               "6 6\n");
}

TEST(ArrayParameterSim, DISABLED_ANestedClassReadsTheArraysAroundIt) {
  ExpectOutput(
      R"(class O; localparam int OA [2] = '{1, 2}; static int sa [2] = '{4, 5};
  class I;
    static function int p(); return OA[1]; endfunction
    static function int q(); return sa[1]; endfunction
  endclass
endclass
module t;
  initial $display("%0d %0d", O::I::p(), O::I::q());
endmodule
)",
      "2 5\n");
}

}  // namespace
