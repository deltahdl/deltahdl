#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(PackedArraySimulation, MultiDimPackedArrayAsSingleVector) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [1:0][7:0] x;\n"
      "  int result;\n"
      "  initial begin\n"
      "    x = 16'hABCD;\n"
      "    result = x;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0xABCDu);
}

TEST(PackedArraySimulation, MultiDimPackedArrayPartSelect) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [1:0][7:0] x;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    x = 16'hABCD;\n"
      "    result = x[1:1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0xABu);
}

TEST(PackedArraySimulation, PackedArrayBitSelect) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic result;\n"
      "  initial begin\n"
      "    x = 8'b10100101;\n"
      "    result = x[0];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1u);
}

TEST(PackedArraySimulation, PartSelectIsUnsigned) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic signed [7:0] x;\n"
      "  logic signed [15:0] result;\n"
      "  initial begin\n"
      "    x = 8'sb10000001;\n"
      "    result = x[7:4];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0x0008u);
}

TEST(PackedArraySimulation, SignedPackedArrayWidensWithSignExtension) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic signed [7:0] x;\n"
      "  logic signed [15:0] result;\n"
      "  initial begin\n"
      "    x = -8'sd2;\n"
      "    result = x;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0xFFFEu);
}

TEST(PackedArraySimulation, IntCanBeSelectedAsPackedArray) {
  auto v = RunAndGet(
      "module t;\n"
      "  int x;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    x = 32'hDEADBEEF;\n"
      "    result = x[31:24];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0xDEu);
}

TEST(PackedArraySimulation, ElementOfPackedArrayIsUnsigned) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [1:0][7:0] x;\n"
      "  logic signed [15:0] result;\n"
      "  initial begin\n"
      "    x[1] = 8'h80;\n"
      "    x[0] = 8'h00;\n"
      "    result = x[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0x0080u);
}

TEST(PackedArraySimulation, ByteCanBeSelectedAsPackedArray) {
  auto v = RunAndGet(
      "module t;\n"
      "  byte x;\n"
      "  logic [3:0] result;\n"
      "  initial begin\n"
      "    x = 8'hAB;\n"
      "    result = x[7:4];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0xAu);
}

TEST(PackedArraySimulation, ElementOfSignedNamedTypeIsSigned) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef logic signed [7:0] s8_t;\n"
      "  typedef bit signed s1_t;\n"
      "  s8_t [1:0] x;\n"
      "  s8_t [1:0][1:0] z;\n"
      "  s1_t [3:0] b;\n"
      "  s8_t [1:0] y [2];\n"
      "  logic signed [15:0] r, rz, rb, ry;\n"
      "  logic signed [31:0] ru;\n"
      "  initial begin\n"
      "    x[1] = 8'h80;\n"
      "    z[1] = 16'h8080;\n"
      "    b[1] = 1'b1;\n"
      "    y[1] = 16'h0101;\n"
      "    y[1][0] = 8'h80;\n"
      "    y[5][0] = 8'h7f;\n"
      "    r = x[1];\n"
      "    rz = z[1][0];\n"
      "    ru = z[1];\n"
      "    rb = b[1];\n"
      "    ry = y[1][0];\n"
      "    $display(\"%h %h %h %h %0d\", r, rz, ru, rb, x[1] < 0);\n"
      "    $display(\"%h %h %0d\", ry, y[1], y[1][0] < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "ff80 ff80 00008080 ffff 1\nff80 0180 1\n");
}

TEST(PackedArraySimulation, ElementOfABlockLocalSignedTypedefIsSigned) {
  SimFixture f;
  std::string out = RunCapture(
      "package pk;\n"
      "  function automatic int pf();\n"
      "    typedef logic signed [3:0] n_t;\n"
      "    n_t [1:0] p;\n"
      "    p = 8'hC3;\n"
      "    return p[1];\n"
      "  endfunction\n"
      "endpackage\n"
      "class C;\n"
      "  function int cm();\n"
      "    typedef bit signed [3:0] n_t;\n"
      "    n_t [2:0][1:0] p;\n"
      "    p = 24'hC3C3C3;\n"
      "    return p[2][1];\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  typedef logic signed [3:0] m_t;\n"
      "  function automatic int af();\n"
      "    typedef logic signed [3:0] n_t;\n"
      "    n_t [1:0] p;\n"
      "    p = 8'hC3;\n"
      "    return p[1];\n"
      "  endfunction\n"
      "  function static int sf();\n"
      "    typedef logic signed [3:0] n_t;\n"
      "    n_t [1:0] p;\n"
      "    p = 8'hC3;\n"
      "    return p[1];\n"
      "  endfunction\n"
      "  task automatic tk(output int r);\n"
      "    typedef logic signed [3:0] n_t;\n"
      "    n_t [1:0] p;\n"
      "    p = 8'hC3;\n"
      "    r = p[1];\n"
      "  endtask\n"
      "  function automatic int chain();\n"
      "    typedef logic signed [3:0] a_t;\n"
      "    typedef a_t b_t;\n"
      "    b_t [1:0] p;\n"
      "    p = 8'hC3;\n"
      "    return p[1];\n"
      "  endfunction\n"
      "  function automatic int outer();\n"
      "    typedef m_t o_t;\n"
      "    o_t [1:0] p;\n"
      "    p = 8'hC3;\n"
      "    return p[1];\n"
      "  endfunction\n"
      "  function automatic string wide();\n"
      "    typedef logic signed [1:0][3:0] w_t;\n"
      "    w_t [1:0] p;\n"
      "    p = 16'hC3C3;\n"
      "    return $sformatf(\"%0d %0d\", p[1], p[1][1]);\n"
      "  endfunction\n"
      "  function automatic string plain();\n"
      "    typedef logic [3:0] v_t;\n"
      "    typedef logic signed [3:0] n_t;\n"
      "    v_t [1:0] u;\n"
      "    n_t s;\n"
      "    u = 8'hC3;\n"
      "    s = 4'hC;\n"
      "    return $sformatf(\"%0d %0d\", u[1], s);\n"
      "  endfunction\n"
      "  function automatic string held();\n"
      "    typedef logic signed [3:0] n_t;\n"
      "    n_t [1:0] sq [$];\n"
      "    n_t [1:0] sd [];\n"
      "    n_t [1:0] sa [int];\n"
      "    sq.push_back(8'hC3);\n"
      "    sd = new[1];\n"
      "    sd[0] = 8'hA5;\n"
      "    sa[2] = 8'h9B;\n"
      "    return $sformatf(\"%0d %0d %0d\", sq[0][1], sd[0][1], sa[2][0]);\n"
      "  endfunction\n"
      "  initial begin : b\n"
      "    typedef logic signed [3:0] k_t;\n"
      "    k_t [1:0] kp;\n"
      "    int r;\n"
      "    C c;\n"
      "    c = new;\n"
      "    kp = 8'hC3;\n"
      "    tk(r);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", kp[1], af(), sf(), r,\n"
      "             pk::pf(), c.cm(), chain());\n"
      "    $display(\"%0d %s %s %s\", outer(), wide(), plain(),\n"
      "             held());\n"
      "  end\n"
      "  initial begin\n"
      "    typedef logic signed [3:0] u_t;\n"
      "    u_t [1:0] up;\n"
      "    up = 8'hC3;\n"
      "    #1 $display(\"%0d %0d\", up[1], up[0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "-4 -4 -4 -4 -4 -4 -4\n-4 -61 12 12 -4 -4 -6 -5\n-4 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(PackedArraySimulation, EnumWithDimsAfterItsBodyIsAnArrayOfIt) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  enum bit [1:0] {A, B, C} [3:0] v;\n"
      "  enum {P, Q} [1:0] w;\n"
      "  struct packed { enum bit [1:0] {X, Y} [2:0] e; bit f; } r;\n"
      "  initial begin\n"
      "    v[1] = B;\n"
      "    v[2] = C;\n"
      "    w[1] = Q;\n"
      "    $display(\"%0d %h %0d %0d\", $bits(v), v, v[2], v[2] == C);\n"
      "    $display(\"%0d %0d %0d %0d\", $bits(w), w[1], w[0], $bits(r));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "8 24 2 1\n64 1 0 7\n");
}

TEST(PackedArraySimulation, AggregateWithDimsAfterItsBodyIsAnArrayOfIt) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  struct packed { logic [7:0] a; logic [7:0] b; } [3:0] s;\n"
      "  typedef union packed { bit [7:0] x; bit [7:0] y; } [2:0] u_t;\n"
      "  u_t u;\n"
      "  struct packed { struct packed { bit [1:0] a; } [2:0] n;\n"
      "                  union packed { bit [1:0] x; bit [1:0] y; } [1:0] m;\n"
      "                  bit f; } q;\n"
      "  initial begin\n"
      "    s = '0;\n"
      "    s[1] = 16'hABCD;\n"
      "    $display(\"%0d %h %h\", $bits(s), s, s[1]);\n"
      "    $display(\"%0d %0d\", $bits(u), $bits(q));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "64 00000000abcd0000 abcd\n24 11\n");
}

TEST(PackedArraySimulation, BlockEnumArrayIsIndexedByElement) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    typedef enum bit [1:0] {A, B, C} [1:0] e_t;\n"
      "    e_t x;\n"
      "    enum logic [2:0] {P, Q} [1:0] w;\n"
      "    enum logic [2:0] {R, S} y;\n"
      "    x[1] = C;\n"
      "    x[0] = B;\n"
      "    w[1] = Q;\n"
      "    w[0] = P;\n"
      "    y = S;\n"
      "    $display(\"%b %b %b %b %b\", x, x[1], w, w[1], y[0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1001 10 001000 001 1\n");
}

TEST(PackedArraySimulation, PackedVectorFormalTakesEveryBit) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  function automatic int h(logic [1:0][3:0] x);\n"
                       "    return x + $bits(x) * 1000;\n"
                       "  endfunction\n"
                       "  initial $display(\"%0d\", h(8'h06));\n"
                       "endmodule\n",
                       f),
            "8006\n");
}

TEST(PackedArraySimulation, PackedArrayOfTypedefInputFormalTakesEveryBit) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef logic [3:0] nib_t;\n"
          "typedef struct packed { logic [3:0] hi; logic [3:0] lo; } ps_t;\n"
          "package pk;\n"
          "  function automatic int f(nib_t [1:0] x);\n"
          "    return x + $bits(x) * 1000;\n"
          "  endfunction\n"
          "  function automatic int g(ps_t [1:0] x);\n"
          "    return x + $bits(x) * 100000;\n"
          "  endfunction\n"
          "endpackage\n"
          "class K #(type T = logic [3:0]);\n"
          "  typedef logic [3:0] kn_t;\n"
          "  static function int f(nib_t [1:0] x);\n"
          "    return x + $bits(x) * 1000;\n"
          "  endfunction\n"
          "  static function int g(ps_t [1:0] x);\n"
          "    return x + $bits(x) * 100000;\n"
          "  endfunction\n"
          "  static function int p(T [1:0] x); return x + $bits(x) * 1000;\n"
          "  endfunction\n"
          "  static function int h(kn_t [1:0] x);\n"
          "    return x + $bits(x) * 1000;\n"
          "  endfunction\n"
          "endclass\n"
          "module t #(type T = logic [3:0]);\n"
          "  function automatic int f(nib_t [1:0] x);\n"
          "    return x + $bits(x) * 1000;\n"
          "  endfunction\n"
          "  function automatic int g(ps_t [1:0] x);\n"
          "    return x + $bits(x) * 100000;\n"
          "  endfunction\n"
          "  function automatic int s(\n"
          "      struct packed { logic [3:0] hi; logic [3:0] lo; } [1:0] x);\n"
          "    return x + $bits(x) * 100000;\n"
          "  endfunction\n"
          "  function automatic int p(T [1:0] x); return x + $bits(x) * 1000;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d %0d\", f(8'h06), g(16'h5A00),\n"
          "             s(16'h5A00), p(8'h06));\n"
          "    $display(\"%0d %0d\", pk::f(8'h06), pk::g(16'h5A00));\n"
          "    $display(\"%0d %0d %0d %0d\", K#()::f(8'h06),\n"
          "             K#()::g(16'h5A00), K#()::p(8'h06), K#()::h(8'h06));\n"
          "  end\n"
          "endmodule\n",
          f),
      "8006 1623040 1623040 8006\n"
      "8006 1623040\n"
      "8006 1623040 8006 8006\n");
}

TEST(PackedArraySimulation,
     PackedArrayOfTypedefOutputAndInoutFormalsTakeEveryBit) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef logic [3:0] nib_t;\n"
          "typedef struct packed { logic [3:0] hi; logic [3:0] lo; } ps_t;\n"
          "package pk;\n"
          "  function automatic void o(output nib_t [1:0] x); x = 8'h96;\n"
          "  endfunction\n"
          "  function automatic void io(inout nib_t [1:0] x); x = x + 1;\n"
          "  endfunction\n"
          "  task automatic to(output ps_t [1:0] x); x = 16'hA5C3; endtask\n"
          "endpackage\n"
          "class K #(type T = logic [3:0]);\n"
          "  typedef logic [3:0] kn_t;\n"
          "  static function void o(output kn_t [1:0] x); x = 8'h96;\n"
          "  endfunction\n"
          "  static function void io(inout T [1:0] x); x = x + 1;\n"
          "  endfunction\n"
          "  static task to(output ps_t [1:0] x); x = 16'hA5C3; endtask\n"
          "endclass\n"
          "module t;\n"
          "  function automatic void o(output nib_t [1:0] x); x = 8'h96; "
          "endfunction\n"
          "  function automatic void io(inout nib_t [1:0] x); x = x + 1; "
          "endfunction\n"
          "  task automatic tk(input nib_t [1:0] x, output int r); r = x + "
          "$bits(x) * 1000; endtask\n"
          "  task automatic to(output ps_t [1:0] x); x = 16'hA5C3; endtask\n"
          "  logic [7:0] b;\n"
          "  logic [15:0] w;\n"
          "  int r;\n"
          "  initial begin\n"
          "    o(b);\n"
          "    $display(\"%h\", b);\n"
          "    b = 8'h7f;\n"
          "    io(b);\n"
          "    $display(\"%h\", b);\n"
          "    tk(8'h06, r);\n"
          "    $display(\"%0d\", r);\n"
          "    to(w);\n"
          "    $display(\"%h\", w);\n"
          "    b = 0;\n"
          "    pk::o(b);\n"
          "    $display(\"%h\", b);\n"
          "    b = 8'h7f;\n"
          "    pk::io(b);\n"
          "    w = 0;\n"
          "    pk::to(w);\n"
          "    $display(\"%h %h\", b, w);\n"
          "    b = 0;\n"
          "    K#()::o(b);\n"
          "    $display(\"%h\", b);\n"
          "    b = 8'h7f;\n"
          "    K#()::io(b);\n"
          "    w = 0;\n"
          "    K#()::to(w);\n"
          "    $display(\"%h %h\", b, w);\n"
          "  end\n"
          "endmodule\n",
          f),
      "96\n"
      "80\n"
      "8006\n"
      "a5c3\n"
      "96\n"
      "80 a5c3\n"
      "96\n"
      "80 a5c3\n");
}

TEST(PackedArraySimulation,
     PackedArrayOfTypeParameterOrTypedefPropertyTakesEveryBit) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct packed { logic [3:0] hi; logic [3:0] lo; } ps_t;\n"
          "typedef logic [2:0] u3_t;\n"
          "package pk;\n"
          "  typedef logic [4:0] p5_t;\n"
          "endpackage\n"
          "class C #(type T = logic [7:0], type P = ps_t);\n"
          "  typedef logic [7:0] bt;\n"
          "  typedef ps_t pt_t;\n"
          "  T [3:0] a;\n"
          "  static T [1:0] s;\n"
          "  bt [3:0] b;\n"
          "  static bt [1:0] sb;\n"
          "  P [1:0] p;\n"
          "  u3_t [1:0] u;\n"
          "  pk::p5_t [1:0] k;\n"
          "  pt_t [1:0] q;\n"
          "  function void t();\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", $bits(a),\n"
          "             $bits(s), $bits(b), $bits(sb), $bits(p), $bits(u),\n"
          "             $bits(k), $bits(q));\n"
          "    a = '1; b = '1; p = 32'h12345A00; u = '1; k = '1;\n"
          "    q = 32'h6789C300;\n"
          "    $display(\"%h %h %h %h %h %h\", a, b, p, u, k, q);\n"
          "  endfunction\n"
          "endclass\n"
          "module m;\n"
          "  C c;\n"
          "  C #(logic [15:0]) d;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    c.t();\n"
          "    d = new;\n"
          "    d.t();\n"
          "  end\n"
          "endmodule\n",
          f),
      "32 16 32 16 16 6 10 16\n"
      "ffffffff ffffffff 5a00 3f 3ff c300\n"
      "64 32 32 16 16 6 10 16\n"
      "ffffffffffffffff ffffffff 5a00 3f 3ff c300\n");
}

TEST(PackedArraySimulation, ElementOfSignedNamedTypeIsSignedInAClassProperty) {
  SimFixture f;
  std::string out = RunCapture(
      "package sp;\n"
      "  typedef logic signed [7:0] p8_t;\n"
      "endpackage\n"
      "import sp::*;\n"
      "typedef logic signed [7:0] u8_t;\n"
      "class C;\n"
      "  typedef logic signed [7:0] s8_t;\n"
      "  s8_t [1:0] x;\n"
      "  static s8_t [1:0] sx;\n"
      "  p8_t [1:0] px;\n"
      "  u8_t [1:0] ux;\n"
      "  sp::p8_t [1:0] qx;\n"
      "  function string own();\n"
      "    return $sformatf(\"%0d %0d %0d %0d %0d %0d\", x[1], sx[1], px[1],\n"
      "                     ux[1], qx[1], x[0]);\n"
      "  endfunction\n"
      "endclass\n"
      "class G #(type T = logic [7:0]);\n"
      "  T [1:0] tx;\n"
      "  function string own();\n"
      "    return $sformatf(\"%0d %0d\", tx[1], tx[1] < 0);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C c;\n"
      "  G g;\n"
      "  logic signed [15:0] r, rs;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    g = new;\n"
      "    c.x = 16'h8001;\n"
      "    C::sx = 16'hFE02;\n"
      "    c.px = 16'h8103;\n"
      "    c.ux = 16'hF004;\n"
      "    c.qx = 16'h8205;\n"
      "    g.tx = 16'h8006;\n"
      "    r = c.x[1];\n"
      "    rs = C::sx[1];\n"
      "    $display(\"%s\", c.own());\n"
      "    $display(\"%h %h %0d %0d %0d\", r, rs, c.px[1] < 0, c.ux[1] < 0,\n"
      "             c.qx[1] < 0);\n"
      "    $display(\"%s\", g.own());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "-128 -2 -127 -16 -126 1\nff80 fffe 1 1 1\n128 0\n");
}

TEST(PackedArraySimulation, PackedArrayOfTypeParameterInAModuleTakesEveryBit) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m #(type T = logic [7:0], parameter int Q [2] = '{0, 2});\n"
          "  T [3:0] a;\n"
          "  T [Q[1]:0] w;\n"
          "  initial begin\n"
          "    a = '1;\n"
          "    w = '1;\n"
          "    $display(\"%0d %h %0d %h\", $bits(a), a, $bits(w), w);\n"
          "  end\n"
          "endmodule\n",
          f),
      "32 ffffffff 24 ffffff\n");
}

}  // namespace
