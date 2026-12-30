#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"

using namespace delta;

namespace {

std::vector<uint32_t> NonConstantLines(const std::string& src,
                                       std::string_view top) {
  ElabFixture f;
  ElaborateSrc(src, f, top);
  const DiagnosticView kDiags = f.diag.Diagnostics();
  std::vector<uint32_t> lines;
  for (const size_t kIndex : kDiags.Matching([](const Diagnostic& diag) {
         return diag.severity == DiagSeverity::kError;
       })) {
    const Diagnostic& diag = kDiags[kIndex];
    EXPECT_NE(diag.message.find("is not an elaboration-time constant"),
              std::string::npos)
        << diag.message;
    EXPECT_EQ(diag.subclause, "16.8") << diag.message;
    lines.push_back(diag.loc.line);
  }
  return lines;
}

void ExpectNonConstantOnlyAt(const std::string& src,
                             const std::vector<uint32_t>& lines,
                             const std::vector<std::string_view>& tops = {
                                 "m"}) {
  std::vector<uint32_t> reported;
  for (std::string_view top : tops) {
    std::ranges::copy(NonConstantLines(src, top), std::back_inserter(reported));
  }
  std::ranges::sort(reported);
  EXPECT_EQ(reported, lines);
}

TEST(SequenceConstantBound, EveryKindOfConstantActualIsAccepted) {
  ExpectNonConstantOnlyAt(R"(package pk;
  parameter int K = 2;
  bit c, d;
  sequence s(n = K); c ##[1:n] d; endsequence
endpackage
module m;
  typedef enum int {ONE = 1, TWO = 2} count_e;
  parameter int P = 2;
  parameter real R = 2.0;
  parameter int Q = $;
  bit clk, a, b;
  int z, K;
  function automatic int twice(int x); return 2 * x; endfunction
  sequence s(n); a ##[1:n] b; endsequence
  assert property (@(posedge clk) s(TWO));
  assert property (@(posedge clk) s(twice(P)));
  assert property (@(posedge clk) s($rtoi(R)));
  assert property (@(posedge clk) s($bits(z)));
  assert property (@(posedge clk) s(pk::K));
  assert property (@(posedge clk) s(Q));
  assert property (@(posedge clk) s(int'(P)));
  assert property (@(posedge clk) pk::s());
  for (genvar i = 1; i < 3; i++) begin : g
    assert property (@(posedge clk) s(i));
  end
endmodule
)",
                          {});
}

TEST(SequenceConstantBound, AVariableReadBesideItsSizeIsReported) {
  ExpectNonConstantOnlyAt(R"(module m;
  bit clk, a, b;
  int z;
  sequence w(n); a ##[$bits(n):n] b; endsequence
  assert property (@(posedge clk) w(z));
  assert property (@(posedge clk) w(8'd40));
endmodule
)",
                          {5});
}

TEST(SequenceConstantBound, AConstantFoundInTheScopeOfItsNameIsAccepted) {
  ExpectNonConstantOnlyAt(R"(interface ifc;
  parameter int P = 2;
  bit c, d;
  sequence s(n = P); c ##[1:n] d; endsequence
endinterface
checker ck(clk, a, b, n, u);
  sequence s(k); a ##[1:k] b; endsequence
  assert property (@(posedge clk) s(n));
  assert property (@(posedge clk) s(u));
endchecker
module m;
  parameter int K = 2;
  bit clk, a, b;
  int z, P;
  ifc i();
  sequence s(n = K); a ##[1:n] b; endsequence
  assert property (@(posedge clk) i.s());
  if (1) begin : g
    localparam int z = 2;
    int K;
    assert property (@(posedge clk) s(z));
    assert property (@(posedge clk) s());
  end
  initial begin
    localparam int z = 2;
    assert property (@(posedge clk) s(z));
  end
  ck k(clk, a, b, 3, $);
endmodule
)",
                          {});
}

TEST(SequenceConstantBound, ACheckersFormalHoldingAConstantIsAccepted) {
  ExpectNonConstantOnlyAt(R"(interface ifc;
  bit c, d;
  sequence s(n); c ##[1:n] d; endsequence
endinterface
checker inner(clk, a, b, n);
  sequence r(k); a ##[1:k] b; endsequence
  assert property (@(posedge clk) r(n));
endchecker
checker outer(clk, a, b, n = $);
  inner k(clk, a, b, n);
endchecker
module m;
  bit clk, a, b;
  ifc i();
  assert property (@(posedge clk) i.s(2));
  outer k1(clk, a, b);
  outer k2(clk, a, b, 3);
endmodule
)",
                          {});
}

TEST(SequenceConstantBound, ANameTheSequenceDeclaresIsNoInstance) {
  ExpectNonConstantOnlyAt(R"(module m;
  bit clk, a, b;
  sequence s(n); a ##[1:n] b; endsequence
  sequence f(s); a ##1 s; endsequence
  sequence l; bit s; (a, s = b) ##1 s; endsequence
  assert property (@(posedge clk) s(2));
  assert property (@(posedge clk) f(b));
  assert property (@(posedge clk) l);
endmodule
)",
                          {});
}

TEST(SequenceConstantBound, AVariableThatHidesAParameterIsReported) {
  ExpectNonConstantOnlyAt(R"(module m;
  parameter int P = 2;
  bit clk, a, b;
  int arr[2];
  sequence s(n); a ##[1:n] b; endsequence
  sequence c(n); @(posedge clk) a ##[1:n] b; endsequence
  assert property (@(posedge clk) s(P));
  if (1) begin : g
    int P;
    assert property (@(posedge clk) s(P));
  end
  initial begin
    int P;
    assert property (@(posedge clk) s(P));
  end
  initial begin
    assert property (@(posedge clk) s(P));
  end
  initial for (int P = 1; P < 3; P++)
    assert property (@(posedge clk) s(P));
  initial foreach (arr[P])
    assert property (@(posedge clk) s(P));
  task wait_for(int P);
    @(c(P));
  endtask
  task wait_local;
    int P;
    @(c(P));
  endtask
endmodule
)",
                          {10, 14, 20, 22, 24, 28});
}

TEST(SequenceConstantBound, APortThatHidesAParameterIsReported) {
  ExpectNonConstantOnlyAt(R"(parameter int U = 2;
module m(input var bit clk, a, b, input var int U);
  sequence s(n); a ##[1:n] b; endsequence
  assert property (@(posedge clk) s(U));
endmodule
module o(input var bit clk, a, b);
  sequence s(n); a ##[1:n] b; endsequence
  assert property (@(posedge clk) s(U));
endmodule
)",
                          {4}, {"m", "o"});
}

TEST(SequenceConstantBound, AUnitOrPackageParameterIsAConstantUnlessHidden) {
  ExpectNonConstantOnlyAt(R"(parameter U = $;
parameter int P = 2;
package pk;
  parameter K = $;
  bit c, d;
  sequence s(n = K); c ##[1:n] d; endsequence
endpackage
sequence us(x, y, n = U); x ##[1:n] y; endsequence
module m;
  import pk::K;
  bit clk, a, b;
  sequence s(n); a ##[1:n] b; endsequence
  sequence d(n = U); a ##[1:n] b; endsequence
  assert property (@(posedge clk) s(U));
  assert property (@(posedge clk) s($unit::U));
  assert property (@(posedge clk) s(K));
  assert property (@(posedge clk) s(pk::K));
  assert property (@(posedge clk) d());
  assert property (@(posedge clk) pk::s());
  assert property (@(posedge clk) us(a, b));
endmodule
module o;
  bit clk, a, b;
  int U, P, K;
  sequence s(n); a ##[1:n] b; endsequence
  assert property (@(posedge clk) s(U));
  assert property (@(posedge clk) s($unit::U));
  assert property (@(posedge clk) s($unit::P));
  assert property (@(posedge clk) s(pk::K));
  assert property (@(posedge clk) us(a, b));
endmodule
)",
                          {26}, {"m", "o"});
}

TEST(SequenceConstantBound, AConstantDefaultIsReadInTheScopeOfItsDeclaration) {
  ExpectNonConstantOnlyAt(R"(parameter int P = 2;
parameter D = $;
typedef enum int {ONE = 1, FOUR = 4} unit_e;
package base;
  localparam int B = 3;
  localparam BD = $;
endpackage
sequence u1(x, y, n = P); x ##[1:n] y; endsequence
sequence u2(x, y, n = FOUR); x ##[1:n] y; endsequence
sequence u3(x, y, n = P + ONE); x ##[1:n] y; endsequence
sequence u4(x, y, n = D); x ##[1:n] y; endsequence
package pk;
  import base::*;
  typedef enum int {TWO = 2} count_e;
  localparam int L = 2;
  sequence s1(x, y, n = TWO); x ##[1:n] y; endsequence
  sequence s2(x, y, n = L); x ##[1:n] y; endsequence
  sequence s3(x, y, n = B); x ##[1:n] y; endsequence
  sequence s4(x, y, n = L + B); x ##[1:n] y; endsequence
  sequence s5(x, y, n = BD); x ##[1:n] y; endsequence
  sequence s6(x, y, n = base::BD); x ##[1:n] y; endsequence
  sequence s7(x, y, n = base::B); x ##[1:n] y; endsequence
endpackage
module m;
  bit clk, a, b;
  int P, D, FOUR, TWO, L, B, BD;
  assert property (@(posedge clk) u1(a, b));
  assert property (@(posedge clk) u2(a, b));
  assert property (@(posedge clk) u3(a, b));
  assert property (@(posedge clk) u4(a, b));
  assert property (@(posedge clk) pk::s1(a, b));
  assert property (@(posedge clk) pk::s2(a, b));
  assert property (@(posedge clk) pk::s3(a, b));
  assert property (@(posedge clk) pk::s4(a, b));
  assert property (@(posedge clk) pk::s5(a, b));
  assert property (@(posedge clk) pk::s6(a, b));
  assert property (@(posedge clk) pk::s7(a, b));
endmodule
)",
                          {});
}

TEST(SequenceConstantBound, AVariableOfAPackageLeftAsTheDefaultIsReported) {
  ExpectNonConstantOnlyAt(
      "parameter int P = 2; parameter int Q = 2; package base; int W, Q; "
      "localparam int B = 3; endpackage\n"
      "package p1; int P; sequence s(x, y, n = P); x ##[1:n] y; endsequence "
      "endpackage module m1; bit clk, a, b; assert property (@(posedge clk) "
      "p1::s(a, b)); endmodule\n"
      "package p2; import base::*; sequence s(x, y, n = W); x ##[1:n] y; "
      "endsequence endpackage module m2; bit clk, a, b; assert property "
      "(@(posedge clk) p2::s(a, b)); endmodule\n"
      "package p3; import base::Q; sequence s(x, y, n = Q); x ##[1:n] y; "
      "endsequence endpackage module m3; bit clk, a, b; assert property "
      "(@(posedge clk) p3::s(a, b)); endmodule\n"
      "package p4; sequence s(x, y, n = base::W); x ##[1:n] y; endsequence "
      "endpackage module m4; bit clk, a, b; assert property (@(posedge clk) "
      "p4::s(a, b)); endmodule\n"
      "package p5; localparam int P = 2; sequence s(x, y, n = P); x ##[1:n] y; "
      "endsequence endpackage module m5; bit clk, a, b; assert property "
      "(@(posedge clk) p5::s(a, b)); endmodule\n"
      "package p6; import base::*; wire [3:0] B; sequence s(x, y, n = B); x "
      "##[1:n] y; endsequence endpackage module m6; bit clk, a, b; assert "
      "property (@(posedge clk) p6::s(a, b)); endmodule\n",
      {2, 3, 4, 5, 7}, {"m1", "m2", "m3", "m4", "m5", "m6"});
}

TEST(SequenceConstantBound, AVariableReachingABoundIndirectlyIsReported) {
  ExpectNonConstantOnlyAt(R"(package pk;
  bit c, d;
  sequence s(n); c ##[1:n] d; endsequence
endpackage
interface ifc;
  bit c, d;
  sequence s(n); c ##[1:n] d; endsequence
endinterface
module m;
  bit clk, a, b;
  int z;
  ifc i();
  sequence s(n); a ##[1:n] b; endsequence
  sequence c(n); @(posedge clk) a ##[1:n] b; endsequence
  sequence h(k); a ##1 s(k + z); endsequence
  sequence l; int v; (a, v = 1) ##1 s(v); endsequence
  property p(q); q; endproperty
  clocking cb @(posedge clk);
    sequence r; a ##1 s(z); endsequence
  endclocking
  assert property (@(posedge clk) pk::s(z));
  assert property (@(posedge clk) pk::s(2));
  assert property (@(posedge clk) i.s(z));
  assert property (@(posedge clk) i.s(2));
  assert property (@(posedge clk) p(a ##1 s(z)));
  assert property (@(posedge clk) p(a ##1 s(2)));
  assert property (@(c(z)) a);
  assert property (@(c(2)) a);
  always @(c(z)) b = 1;
  always @(c(2)) b = 0;
endmodule
)",
                          {15, 16, 19, 21, 23, 25, 27, 29});
}

TEST(SequenceConstantBound, EveryPlaceAFormalReachesABoundFromIsReported) {
  ExpectNonConstantOnlyAt(R"(module m;
  typedef struct packed {int hi; int lo;} pair_t;
  bit clk, a, b;
  int z;
  wire [3:0] w;
  pair_t st;
  sequence s(n); a ##[1:n] b; endsequence
  sequence c(n); @(posedge clk) a ##[1:n] b; endsequence
  sequence g(n); a ##[1:$clog2(n)] b; endsequence
  sequence h(n); a ##[1:n + 1] b; endsequence
  sequence f(n); a ##[1:n.hi] b; endsequence
  sequence q; @(posedge clk) a ##1 @(c(z)) b; endsequence
  sequence r; @(posedge clk) a ##1 @(c(2)) b; endsequence
  assert property (@(posedge clk) s(w));
  assert property (@(posedge clk) g(z));
  assert property (@(posedge clk) g(4));
  assert property (@(posedge clk) h(z));
  assert property (@(posedge clk) h(2));
  assert property (@(posedge clk) f(st));
  assert property (@(posedge clk)
    case (a) c(z).triggered: b; default: a; endcase);
  assert property (@(posedge clk)
    case (a) c(2).triggered: b; default: a; endcase);
endmodule
)",
                          {12, 14, 15, 17, 19, 21});
}

TEST(SequenceConstantBound, AVariableThatReachesNoBoundIsAccepted) {
  ExpectNonConstantOnlyAt(R"(module m;
  class box;
    int n;
  endclass
  parameter int P = 2;
  bit clk, a, b;
  int z, i, X;
  sequence s(n); a ##[1:n] b; endsequence
  sequence e(x); a ##1 x; endsequence
  sequence k(y); b ##1 e(y); endsequence
  property held(p); p and (1'b1 |=> held(p)); endproperty
  assert property (@(posedge clk) k(z));
  assert property (@(posedge clk) held(a));
  initial begin
    typedef enum int {X = 2, Y = 3} count_e;
    assert property (@(posedge clk) s(X));
  end
  initial for (i = 0; i < 2; i++)
    assert property (@(posedge clk) s(P));
  initial begin
    box o;
    o = new;
  end
endmodule
)",
                          {});
}

TEST(SequenceConstantBound, OnlyTheFormalThatReachesTheBoundIsHeldToAConstant) {
  ExpectNonConstantOnlyAt(R"(module m;
  bit clk, a, b;
  int z;
  sequence s(n); a ##[1:n] b; endsequence
  sequence w(n, y); s(n) ##1 y; endsequence
  sequence v(n, y); b ##[1:n] a ##1 s(2) ##1 y; endsequence
  assert property (@(posedge clk) w(2, z));
  assert property (@(posedge clk) w(z, a));
  assert property (@(posedge clk) v(2, z));
  assert property (@(posedge clk) v(z, a));
endmodule
)",
                          {8, 10});
}

TEST(SequenceConstantBound, AVariableLeftAsTheDefaultIsReportedInEveryScope) {
  ExpectNonConstantOnlyAt(
      "package pk; bit c, d; int v; sequence s(n = v); c ##[1:n] d; "
      "endsequence endpackage module m1; bit clk; assert property (@(posedge "
      "clk) pk::s()); endmodule\n"
      "interface ifc; bit c, d; int v; sequence s(n = v); c ##[1:n] d; "
      "endsequence endinterface module m2; bit clk; ifc i(); assert property "
      "(@(posedge clk) i.s()); endmodule\n"
      "bit uc, ud; int uv; sequence us(n = uv); uc ##[1:n] ud; endsequence "
      "module m3; bit clk; assert property (@(posedge clk) us()); endmodule\n"
      "module m4; bit clk, a, b; if (1) begin : g int v; sequence s(n = v); a "
      "##[1:n] b; endsequence assert property (@(posedge clk) s()); end "
      "endmodule\n"
      "module m5; bit clk, a, b; int v; clocking cb @(posedge clk); sequence "
      "s(n = v); a ##[1:n] b; endsequence endclocking assert property "
      "(cb.s()); endmodule\n",
      {1, 2, 3, 4, 5}, {"m1", "m2", "m3", "m4", "m5"});
}

TEST(SequenceConstantBound, AVariableInAnAssertionsClockOrDisableIsReported) {
  ExpectNonConstantOnlyAt(R"(module m;
  bit clk, a, b;
  int z;
  sequence c(n); @(posedge clk) a ##[1:n] b; endsequence
  property p(q); q; endproperty
  property t(n); @(c(n)) a; endproperty
  assert property (@(c(z)) p(a));
  assert property (@(c(2)) p(a));
  assert property (@(posedge clk) disable iff (c(z).triggered) p(a));
  assert property (@(posedge clk) disable iff (c(2).triggered) p(a));
  assert property (@(posedge clk) p(a))
    else if (c(z).triggered) $display("late");
  assert property (@(posedge clk) p(a))
    else if (c(2).triggered) $display("late");
  assert property (t(z));
  assert property (t(2));
  clocking cv @(c(z));
    input a;
  endclocking
  clocking cc @(c(2));
    input a;
  endclocking
  initial begin
    assert property (@(c(z)) p(a));
    assert property (@(c(2)) p(a));
    assert property (@(posedge clk) disable iff (c(z).triggered) p(a));
  end
endmodule
)",
                          {7, 9, 12, 15, 17, 24, 26});
}

TEST(SequenceConstantBound, AVariableInACaseOrIfOfAPropertyIsReported) {
  ExpectNonConstantOnlyAt(R"(module m;
  bit clk, a, b;
  int z;
  sequence s(n); a ##[1:n] b; endsequence
  sequence c(n); @(posedge clk) a ##[1:n] b; endsequence
  assert property (@(posedge clk) case (c(z).triggered) 1'b1: b; default: a; endcase);
  assert property (@(posedge clk) case (c(2).triggered) 1'b1: b; default: a; endcase);
  assert property (@(posedge clk) case (a) 1'b1: s(z); default: a; endcase);
  assert property (@(posedge clk) case (a) 1'b1: s(2); default: a; endcase);
  assert property (@(posedge clk) case (a) 1'b1: b; default: s(z); endcase);
  assert property (@(posedge clk) case (a) 1'b1: b; default: s(2); endcase);
  assert property (@(posedge clk) if (c(z).triggered) b else a);
  assert property (@(posedge clk) if (c(2).triggered) b else a);
  assert property (@(posedge clk) if (a) s(z) else b);
  assert property (@(posedge clk) if (a) b else s(z));
  assert property (@(posedge clk) if (a) s(2) else s(2));
endmodule
)",
                          {6, 8, 10, 12, 14, 15});
}

TEST(SequenceConstantBound,
     AnEnumConstantOfAPackageOrTheUnitIsAcceptedBesideAVariable) {
  ExpectNonConstantOnlyAt(R"(typedef enum int {ONE = 1, FOUR = 4} unit_e;
int uv;
package pk;
  typedef enum int {TWO = 2} count_e;
  int v;
endpackage
module m;
  import pk::*;
  bit clk, a, b;
  sequence s(n); a ##[1:n] b; endsequence
  assert property (@(posedge clk) s(FOUR));
  assert property (@(posedge clk) s($unit::FOUR));
  assert property (@(posedge clk) s(TWO));
  assert property (@(posedge clk) s(pk::TWO));
  assert property (@(posedge clk) s(TWO + $unit::ONE));
  assert property (@(posedge clk) s(uv));
  assert property (@(posedge clk) s($unit::uv));
  assert property (@(posedge clk) s(v));
  assert property (@(posedge clk) s(pk::v));
  assert property (@(posedge clk) s(TWO + v));
endmodule
)",
                          {16, 17, 18, 19, 20});
}

TEST(SequenceConstantBound, ARealOrStringParameterIsAConstantBesideAVariable) {
  ExpectNonConstantOnlyAt(R"(parameter real UR = 2.0;
parameter string US = "ab";
real ur;
package pk;
  parameter real KR = 2.0;
endpackage
module m;
  import pk::*;
  parameter string MS = "abc";
  bit clk, a, b;
  real r;
  string t;
  sequence s(n); a ##[1:n] b; endsequence
  sequence g(n); a ##[1:$rtoi(n)] b; endsequence
  assert property (@(posedge clk) g(UR));
  assert property (@(posedge clk) g($unit::UR));
  assert property (@(posedge clk) g(KR));
  assert property (@(posedge clk) g(pk::KR));
  assert property (@(posedge clk) g(r));
  assert property (@(posedge clk) g(ur));
  assert property (@(posedge clk) s(US.len()));
  assert property (@(posedge clk) s(MS.len()));
  assert property (@(posedge clk) s(t.len()));
endmodule
)",
                          {19, 20, 23});
}

TEST(SequenceConstantBound, AUnitParameterNamedInACheckerIsAccepted) {
  ExpectNonConstantOnlyAt(R"(parameter U = $;
parameter int P = 2;
sequence us(x, y, n); x ##[1:n] y; endsequence
checker inner(clk, a, b, n);
  assert property (@(posedge clk) us(a, b, n));
endchecker
checker outer(clk, a, b);
  inner i1(clk, a, b, U);
  inner i2(clk, a, b, P);
  assert property (@(posedge clk) us(a, b, U));
  assert property (@(posedge clk) us(a, b, P));
  assert property (@(posedge clk) us(a, b, $unit::U));
endchecker
module m;
  bit clk, a, b;
  int U, P;
  outer k(clk, a, b);
endmodule
)",
                          {});
}

TEST(SequenceConstantBound, APortOfEveryDirectionIsReported) {
  ExpectNonConstantOnlyAt(
      R"(module m(input var bit clk, a, b, input var int n = 3, input var int k,
         inout wire [3:0] w, output var int o);
  sequence s(x); a ##[1:x] b; endsequence
  assert property (@(posedge clk) s(n));
  assert property (@(posedge clk) s(k));
  assert property (@(posedge clk) s(w));
  assert property (@(posedge clk) s(o));
  assert property (@(posedge clk) s(2));
endmodule
)",
      {4, 5, 6, 7});
}

}  // namespace
