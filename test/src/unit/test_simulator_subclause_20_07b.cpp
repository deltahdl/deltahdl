#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string Query(const std::string& src) {
  SimFixture f;
  return RunCapture(src, f);
}

std::string DisplayInner(const std::string& name) {
  std::string out = "    $display(\"%0d %0d %0d %0d %0d\"";
  for (const char* query : {"$left", "$right", "$increment", "$low", "$high"})
    out.append(", ").append(query).append("(").append(name).append(", 2)");
  return out.append(");\n");
}

TEST(ArrayQueryInnerDirection,
     AModuleArrayAndAHierarchicalOneKeepEachDirection) {
  EXPECT_EQ(Query("module sub;\n"
                  "  int hm [2][6:4];\n"
                  "endmodule\n"
                  "module t;\n"
                  "  int m [2][6:4];\n"
                  "  int u [2][4:6];\n"
                  "  sub s ();\n"
                  "  initial begin\n" +
                  DisplayInner("m") + DisplayInner("u") + DisplayInner("s.hm") +
                  "  end\n"
                  "endmodule\n"),
            "6 4 1 4 6\n4 6 -1 4 6\n6 4 1 4 6\n");
}

TEST(ArrayQueryInnerDirection, APackageArrayKeepsItsDirectionNamedEitherWay) {
  EXPECT_EQ(Query("package pk;\n"
                  "  int pm [2][6:4];\n"
                  "  int pu [2][4:6];\n"
                  "endpackage\n"
                  "module t;\n"
                  "  import pk::pu;\n"
                  "  initial begin\n" +
                  DisplayInner("pk::pm") + DisplayInner("pu") +
                  "  end\n"
                  "endmodule\n"),
            "6 4 1 4 6\n4 6 -1 4 6\n");
}

TEST(ArrayQueryInnerDirection, ACompilationUnitArrayKeepsItsDirection) {
  EXPECT_EQ(Query("int um [2][6:4];\n"
                  "int uu [2][4:6];\n"
                  "module t;\n"
                  "  initial begin\n" +
                  DisplayInner("um") + DisplayInner("$unit::uu") +
                  "  end\n"
                  "endmodule\n"),
            "6 4 1 4 6\n4 6 -1 4 6\n");
}

TEST(ArrayQueryInnerDirection, AClassPropertyKeepsItsDirectionThroughAHandle) {
  EXPECT_EQ(Query("module t;\n"
                  "  class C;\n"
                  "    int cm [2][6:4];\n"
                  "    int cu [2][4:6];\n"
                  "    function void own();\n" +
                  DisplayInner("cm") +
                  "    endfunction\n"
                  "  endclass\n"
                  "  C c = new;\n"
                  "  initial begin\n" +
                  DisplayInner("c.cm") + DisplayInner("c.cu") +
                  "    c.own();\n"
                  "  end\n"
                  "endmodule\n"),
            "6 4 1 4 6\n4 6 -1 4 6\n6 4 1 4 6\n");
}

TEST(ArrayQueryInnerDirection, AStaticPropertyNamedThroughItsClassIsAnArray) {
  EXPECT_EQ(Query("module t;\n"
                  "  class C;\n"
                  "    static int sm [2][6:4];\n"
                  "  endclass\n"
                  "  initial begin\n" +
                  DisplayInner("C::sm") +
                  "    $display(\"%0d %0d %0d %0d\", $size(C::sm), "
                  "$dimensions(C::sm),\n"
                  "             $unpacked_dimensions(C::sm), $left(C::sm));\n"
                  "  end\n"
                  "endmodule\n"),
            "6 4 1 4 6\n2 3 2 0\n");
}

TEST(ArrayQueryInnerDirection, ARowOfAClassPropertyAnswersForItsOwnDimension) {
  EXPECT_EQ(Query("module t;\n"
                  "  class C;\n"
                  "    int cm [2][6:4];\n"
                  "    int t [2][3:1][5:4];\n"
                  "  endclass\n"
                  "  C c = new;\n"
                  "  initial begin\n"
                  "    $display(\"%0d %0d %0d %0d\", $left(c.cm[1]), "
                  "$right(c.cm[1]),\n"
                  "             $increment(c.cm[1]), $size(c.cm[1]));\n"
                  "    $display(\"%0d %0d %0d %0d\", $dimensions(c.t[0]), "
                  "$left(c.t[0]),\n"
                  "             $left(c.t[0], 2), $size(c.t[1], 2));\n"
                  "  end\n"
                  "endmodule\n"),
            "6 4 1 3\n3 3 5 2\n");
}

TEST(ArrayQueryInnerDirection, ARealMemberOfAStructureHasNoDimension) {
  EXPECT_EQ(Query("module t;\n"
                  "  typedef struct { real r; int i; } st;\n"
                  "  st s;\n"
                  "  initial begin\n"
                  "    s.r = 2.5;\n"
                  "    $display(\"%0d %0d %0d %0d\", $dimensions(s.r), "
                  "$dimensions(s.i),\n"
                  "             $left(s.r), $left(s.i));\n"
                  "  end\n"
                  "endmodule\n"),
            "0 1 x 31\n");
}

TEST(ArrayQueryInnerDirection, AnAutomaticArrayKeepsItsDirection) {
  EXPECT_EQ(Query("module t;\n"
                  "  function automatic void f();\n"
                  "    int am [2][6:4];\n"
                  "    int au [2][4:6];\n" +
                  DisplayInner("am") + DisplayInner("au") +
                  "  endfunction\n"
                  "  initial f();\n"
                  "endmodule\n"),
            "6 4 1 4 6\n4 6 -1 4 6\n");
}

TEST(ArrayQueryInnerDirection,
     EachInnerDimensionOfAThreeDimensionalArrayKeepsIt) {
  EXPECT_EQ(Query("module t;\n"
                  "  int t3 [2][3:1][5:4];\n"
                  "  initial begin\n"
                  "    $display(\"%0d %0d %0d %0d %0d %0d\", $left(t3, 2), "
                  "$right(t3, 2),\n"
                  "             $increment(t3, 2), $left(t3, 3), $right(t3, "
                  "3),\n"
                  "             $increment(t3, 3));\n"
                  "  end\n"
                  "endmodule\n"),
            "3 1 1 5 4 1\n");
}

constexpr const char* kStagedTypes =
    "typedef logic [5:2] nib_t;\n"
    "typedef logic [1:0][3:0] pair_t;\n"
    "typedef nib_t [2:1] r_t;\n"
    "typedef logic [7:0] byte_t;\n";

TEST(ArrayQueryStagedPackedDims,
     AVariableAndATypeCountEveryStageOfTheirTypedefs) {
  EXPECT_EQ(Query(std::string(kStagedTypes) +
                  "module t;\n"
                  "  pair_t [1:0] vq [2];\n"
                  "  r_t z [3];\n"
                  "  r_t zz;\n"
                  "  initial begin\n"
                  "    $display(\"%0d %0d %0d %0d %0d %0d\", $dimensions(vq), "
                  "$size(vq, 2),\n"
                  "             $size(vq, 3), $size(vq, 4), $left(vq, 4), "
                  "$right(vq, 4));\n"
                  "    $display(\"%0d %0d %0d %0d %0d %0d\", $dimensions(r_t), "
                  "$left(r_t, 2),\n"
                  "             $dimensions(z), $left(z, 2), $left(z, 3), "
                  "$right(z, 3));\n"
                  "    $display(\"%0d %0d %0d\", $dimensions(zz), $left(zz), "
                  "$left(zz, 2));\n"
                  "  end\n"
                  "endmodule\n"),
            "4 2 2 4 3 0\n2 5 3 2 5 2\n2 2 5\n");
}

TEST(ArrayQueryStagedPackedDims, AMemberArrayCountsItsOwnAndItsTypedefsDims) {
  EXPECT_EQ(
      Query(std::string(kStagedTypes) +
            "typedef struct {\n"
            "  logic [1:0][3:0] w [2]; byte_t [1:0] b [2]; logic [5:2] p "
            "[2];\n"
            "  pair_t [1:0] q [2]; nib_t n [2]; nib_t [2:1] r [2]; int a "
            "[3];\n"
            "} s_t;\n"
            "module t;\n"
            "  s_t st;\n"
            "  initial begin\n"
            "    $display(\"%0d %0d %0d %0d %0d\", $dimensions(st.w), "
            "$size(st.w, 2),\n"
            "             $size(st.w, 3), $left(st.w, 3), $left(st.p, "
            "2));\n"
            "    $display(\"%0d %0d %0d\", $dimensions(st.b), $size(st.b, "
            "3),\n"
            "             $left(st.b, 3));\n"
            "    $display(\"%0d %0d %0d %0d\", $dimensions(st.q), "
            "$size(st.q, 2),\n"
            "             $size(st.q, 3), $size(st.q, 4));\n"
            "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", "
            "$dimensions(st.n),\n"
            "             $left(st.n, 2), $right(st.n, 2), "
            "$dimensions(st.r),\n"
            "             $left(st.r, 3), $dimensions(st.a), $left(st.a, "
            "2));\n"
            "  end\n"
            "endmodule\n"),
      "3 2 4 3 5\n3 8 7\n4 2 2 4\n2 5 2 3 5 2 31\n");
}

TEST(ArrayQueryStagedPackedDims, AMemberOrAnElementOfOneAnswersForWhatItNames) {
  EXPECT_EQ(Query(std::string(kStagedTypes) +
                  "typedef struct {\n"
                  "  nib_t nm; pair_t pm; nib_t n [2]; pair_t [1:0] q [2];\n"
                  "} s_t;\n"
                  "module t;\n"
                  "  s_t st;\n"
                  "  initial begin\n"
                  "    $display(\"%0d %0d %0d %0d\", $left(st.nm), "
                  "$dimensions(st.pm),\n"
                  "             $left(st.pm, 2), $size(st.pm, 2));\n"
                  "    $display(\"%0d %0d %0d\", $left(st.n[0]), "
                  "$dimensions(st.q[1]),\n"
                  "             $size(st.q[1], 3));\n"
                  "    $display(\"%0d %0d %0d\", $dimensions(st.q[1][1]), "
                  "$left(st.q[1][1]),\n"
                  "             $dimensions(st.n[0][5]));\n"
                  "  end\n"
                  "endmodule\n"),
            "5 2 3 4\n5 3 4\n2 1 1\n");
}

TEST(ArrayQueryStagedPackedDims, AMemberReachedAnyWayCountsTheStagesOfItsType) {
  EXPECT_EQ(Query("typedef logic [5:2] nib_t;\n"
                  "typedef struct { nib_t n [2]; } us_t;\n"
                  "typedef struct packed { nib_t [1:0] a; nib_t b; } ps_t;\n"
                  "us_t ust;\n"
                  "package pk;\n"
                  "  typedef logic [5:2] pnib_t;\n"
                  "  typedef struct { pnib_t n [2]; } ps2_t;\n"
                  "  ps2_t pst;\n"
                  "endpackage\n"
                  "module t;\n"
                  "  class C; us_t s; endclass\n"
                  "  C c = new;\n"
                  "  ps_t pp;\n"
                  "  initial\n"
                  "    $display(\"%0d %0d %0d %0d %0d %0d\", $left(ust.n, 2), "
                  "$left(c.s.n, 2),\n"
                  "             $left(pk::pst.n, 2), $dimensions(pp.a), "
                  "$left(pp.a, 2),\n"
                  "             $left(pp.b));\n"
                  "endmodule\n"),
            "5 5 5 2 5 5\n");
}

TEST(ArrayQueryStagedPackedDims, ATypeWithNoPackedRangeAnswersForItsVector) {
  EXPECT_EQ(Query("typedef int int_t;\n"
                  "typedef int_t i2_t;\n"
                  "typedef byte b_t;\n"
                  "typedef string s_t;\n"
                  "typedef enum logic [3:0] {C = 4'h0, D = 4'h9} f_t;\n"
                  "module t;\n"
                  "  initial begin\n"
                  "    $display(\"%0d %0d %0d %0d %0d\", $dimensions(i2_t), "
                  "$left(i2_t),\n"
                  "             $right(int_t), $size(b_t), $left(b_t));\n"
                  "    $display(\"%0d %0d %0d %0d\", $left(D), $size(D), "
                  "$dimensions(s_t),\n"
                  "             $left(f_t));\n"
                  "  end\n"
                  "endmodule\n"),
            "1 31 0 8 7\n3 4 1 3\n");
}

TEST(ArrayQueryTypeParamDims, AVariableOverATypeParameterCountsItsActualsDims) {
  EXPECT_EQ(
      Query("typedef logic [5:2] nib_t;\n"
            "module m #(parameter int W = 3,\n"
            "           parameter type T = logic [W:0][1:0],\n"
            "           parameter type U = nib_t [2:1]);\n"
            "  T [1:0] a;\n"
            "  U [1:0] b;\n"
            "  typedef U [2:0] tt;\n"
            "  tt x;\n"
            "  string s;\n"
            "  initial s = $sformatf(\"%0d %0d %0d %0d %0d %0d %0d\",\n"
            "      $dimensions(a), $left(a, 2), $left(a, 3), $dimensions(b),\n"
            "      $left(b, 3), $dimensions(x), $left(x, 3));\n"
            "endmodule\n"
            "module top;\n"
            "  localparam V = 6;\n"
            "  m u1();\n"
            "  m #(.W(1)) u2();\n"
            "  m #(.T(logic [V-1:0]), .U(logic [V-3:V-4][V-1:V-4])) u3();\n"
            "  initial #1 $display(\"%s\\n%s\\n%s\", u1.s, u2.s, u3.s);\n"
            "endmodule\n"),
      "3 3 1 3 5 3 5\n3 1 1 3 5 3 5\n2 5 x 3 5 3 5\n");
}

TEST(ArrayQueryTypeParamDims, ATypeParameterNamedInAQueryAnswersForItsActual) {
  EXPECT_EQ(
      Query("typedef logic [5:2] nib_t;\n"
            "module m #(parameter int W = 3,\n"
            "           parameter type T = logic [W:0][1:0],\n"
            "           parameter type U = nib_t [2:1],\n"
            "           parameter type V = int);\n"
            "  string s;\n"
            "  initial s = $sformatf(\"%0d %0d %0d %0d %0d %0d %0d %0d\",\n"
            "      $dimensions(T), $left(T), $left(T, 2), $dimensions(U),\n"
            "      $size(U, 2), $left(U, 2), $left(V), $dimensions(V));\n"
            "endmodule\n"
            "module top;\n"
            "  localparam V = 6;\n"
            "  m u1();\n"
            "  m #(.W(1)) u2();\n"
            "  m #(.T(logic [V-1:0]), .V(byte)) u3();\n"
            "  initial #1 $display(\"%s\\n%s\\n%s\", u1.s, u2.s, u3.s);\n"
            "endmodule\n"),
      "2 3 1 2 4 5 31 1\n2 1 1 2 4 5 31 1\n1 5 x 2 4 5 7 1\n");
}

TEST(ArrayQueryTypeParamDims,
     AGenerateBlockOrInterfaceTypeParameterAnswersForItsActual) {
  EXPECT_EQ(
      Query(
          "typedef logic [5:2] nib_t;\n"
          "interface ifc #(parameter type T = logic [1:0][2:0]);\n"
          "  T [3:0] w;\n"
          "endinterface\n"
          "module n;\n"
          "  typedef logic [7:0] T;\n"
          "  T [1:0] y;\n"
          "endmodule\n"
          "module m #(parameter type T = nib_t [2:1]);\n"
          "  T [1:0] a;\n"
          "  if (1) begin : gb\n"
          "    localparam type L = logic [2:0][1:0];\n"
          "    L [1:0] z;\n"
          "    L [1:0] zz [2];\n"
          "    string s;\n"
          "    initial s = $sformatf(\"%0d %0d %0d %0d %0d %0d\",\n"
          "        $dimensions(z), $left(z, 2), $dimensions(L), $left(L),\n"
          "        $dimensions(zz), $left(zz, 3));\n"
          "  end\n"
          "endmodule\n"
          "module top;\n"
          "  n un();\n"
          "  m u();\n"
          "  ifc i1();\n"
          "  ifc #(.T(nib_t)) i2();\n"
          "  initial #1 $display(\"%s %0d %0d %0d %0d %0d %0d %0d\", u.gb.s,\n"
          "      $dimensions(u.a), $left(u.a, 3), $dimensions(i1.w),\n"
          "      $left(i1.w, 3), $dimensions(i2.w), $left(i2.w, 2),\n"
          "      $dimensions(un.y));\n"
          "endmodule\n"),
      "3 2 2 2 4 2 3 5 3 2 2 5 2\n");
}

TEST(ArrayQueryTypeParamDims,
     AMemberOfATypeParametersTypeCountsItsActualsDims) {
  EXPECT_EQ(
      Query("typedef logic [5:2] nib_t;\n"
            "module m #(parameter type T = logic [2:0][1:0],\n"
            "           parameter type U = nib_t [2:1]);\n"
            "  typedef struct { U f; T g [2]; T h; } s_t;\n"
            "  s_t st;\n"
            "  string s;\n"
            "  initial s = $sformatf(\"%0d %0d %0d %0d %0d %0d\",\n"
            "      $dimensions(st.f), $left(st.f, 2), $dimensions(st.g),\n"
            "      $left(st.g, 3), $dimensions(st.h), $left(st.h, 2));\n"
            "endmodule\n"
            "module top;\n"
            "  m u1();\n"
            "  m #(.T(logic [4:1]), .U(logic [1:0][2:0][3:0])) u2();\n"
            "  initial #1 $display(\"%s\\n%s\", u1.s, u2.s);\n"
            "endmodule\n"),
      "2 5 3 1 2 1\n3 2 2 x 1 x\n");
}

TEST(ArrayQueryConstantOperand, ALoopIndexOrLocalparamIsQueriedAsItsType) {
  EXPECT_EQ(
      Query("module m;\n"
            "  localparam int P = 5;\n"
            "  localparam logic [6:3] Q = 0;\n"
            "  for (genvar g = 0; g < 1; g++) begin : b\n"
            "    string s;\n"
            "    initial s = $sformatf(\"%0d %0d %0d\", $left(g), "
            "$size(g),\n"
            "                          $dimensions(g));\n"
            "  end\n"
            "  initial #1 $display(\"%s %0d %0d %0d %0d\", b[0].s, "
            "$left(P),\n"
            "                      $dimensions(P), $left(Q), $right(Q));\n"
            "endmodule\n"
            "module top; m u(); endmodule\n"),
      "31 32 1 31 1 6 3\n");
}

constexpr std::string_view kPackedPropertyClasses =
    "package pk;\n"
    "  typedef logic [3:2] b_t;\n"
    "endpackage\n"
    "typedef logic [4:1] nib_t;\n"
    "class B;\n"
    "  logic [7:6][2:0] bp;\n"
    "endclass\n"
    "class C #(int W = 4, type T = logic [3:1][1:0]) extends B;\n"
    "  logic [5:2] p;\n"
    "  nib_t [1:0] n;\n"
    "  pk::b_t [2:1] pb;\n"
    "  logic [W+1:2] a;\n"
    "  T t;\n"
    "  static logic [W:1] sa;\n"
    "  function string own();\n"
    "    return $sformatf(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", $left(p),\n"
    "        $right(p), $left(this.p), $dimensions(n), $left(n, 2), $left(a),\n"
    "        $left(t, 2), $left(bp, 2), $left(sa));\n"
    "  endfunction\n"
    "endclass\n"
    "class H;\n"
    "  C c = new;\n"
    "endclass\n";

TEST(ArrayQueryClassPackedDims, APropertysPackedRangesAreItsDeclaredOnes) {
  EXPECT_EQ(
      Query(
          std::string(kPackedPropertyClasses) +
          "typedef C #(6, logic [2:5]) c6_t;\n"
          "module top;\n"
          "  C c = new;\n"
          "  c6_t c6 = new;\n"
          "  H h = new;\n"
          "  initial begin\n"
          "    $display(\"%s | %s\", c.own(), c6.own());\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", $left(c.p),\n"
          "        $right(c.p), $dimensions(c.n), $left(c.n, 2), $left(c.pb),\n"
          "        $left(c.pb, 2), $left(c.bp), $left(c.bp, 2), "
          "$left(h.c.p));\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", $left(c6.a), "
          "$right(c6.a),\n"
          "        $left(c6.t), $right(c6.t), $left(c6_t::sa), "
          "$left(C#()::sa));\n"
          "  end\n"
          "endmodule\n"),
      "5 2 5 2 4 5 1 2 4 | 5 2 5 2 4 7 x 2 6\n"
      "5 2 2 4 2 3 7 2 5\n"
      "7 2 2 5 6 4\n");
}

TEST(ArrayQueryClassPackedDims, ASelectOfAPropertyDropsTheDimensionsItTakes) {
  EXPECT_EQ(
      Query("class C;\n"
            "  logic [2:1][4:1] n;\n"
            "  logic [5:2] up [2];\n"
            "  logic [7:6][3:1] w [3:4];\n"
            "  logic [5:3] p;\n"
            "  function string hidden();\n"
            "    logic [9:7] p;\n"
            "    return $sformatf(\"%0d %0d\", $left(p), $left(this.p));\n"
            "  endfunction\n"
            "endclass\n"
            "module top;\n"
            "  C c = new;\n"
            "  initial begin\n"
            "    $display(\"%0d %0d %0d | %0d %0d %0d | %0d %0d %0d | %s\",\n"
            "        $dimensions(c.n[1]), $left(c.n[1]), $right(c.n[1]),\n"
            "        $left(c.up, 2), $left(c.up[0]), $dimensions(c.up[0]),\n"
            "        $left(c.w[3]), $left(c.w[3][7]), $dimensions(c.w[3][7]),\n"
            "        c.hidden());\n"
            "  end\n"
            "endmodule\n"),
      "1 4 1 | 5 5 1 | 7 3 1 | 9 5\n");
}

TEST(ArrayQueryClassPackedDims, ATypeParameterPropertyKeepsNegativeBounds) {
  EXPECT_EQ(Query("class C #(type T = int); T v; endclass\n"
                  "module top;\n"
                  "  C #(logic [-1:-4]) c = new;\n"
                  "  initial $display(\"%0d %0d %0d\", $bits(c.v), $left(c.v), "
                  "$right(c.v));\n"
                  "endmodule\n"),
            "4 -1 -4\n");
}

TEST(ArrayQueryDimensionlessTypes, ATypeNameOfANonVectorTypeHasNoDimensions) {
  EXPECT_EQ(
      Query("class C; endclass\n"
            "module top;\n"
            "  typedef real r_t;\n"
            "  typedef shortreal sr_t;\n"
            "  typedef realtime rt_t;\n"
            "  typedef event ev_t;\n"
            "  typedef chandle ch_t;\n"
            "  typedef struct {int a;} us_t;\n"
            "  typedef union {int a; bit [3:0] b;} uu_t;\n"
            "  typedef struct packed {logic [2:0] a;} ps_t;\n"
            "  typedef C c_t;\n"
            "  initial begin\n"
            "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", "
            "$dimensions(r_t),\n"
            "        $dimensions(sr_t), $dimensions(rt_t), $dimensions(ev_t),\n"
            "        $dimensions(ch_t), $dimensions(us_t), $dimensions(uu_t),\n"
            "        $dimensions(ps_t));\n"
            "    $display(\"%0d %0d %0d %0d | %0d %0d %0d\", $left(r_t),\n"
            "        $size(us_t), $high(uu_t), $left(ps_t), $dimensions(C),\n"
            "        $dimensions(c_t), $left(c_t));\n"
            "  end\n"
            "endmodule\n"),
      "0 0 0 0 0 0 0 1\nx x x 2 | 0 0 x\n");
}

TEST(ArrayQueryCallResult, AFunctionCallIsQueriedAsItsDeclaredResultType) {
  EXPECT_EQ(
      Query(
          "module t #(parameter type T = logic [5:3]);\n"
          "  typedef logic [7:4] n_t;\n"
          "  logic [9:8] v;\n"
          "  int q [$] = '{1, 2};\n"
          "  function logic [7:4] f(); return 4'ha; endfunction\n"
          "  function logic [0:3] g(); return 4'h0; endfunction\n"
          "  function logic [3:0][1:2] h(); return 8'h0; endfunction\n"
          "  function n_t k(); return 4'h0; endfunction\n"
          "  function n_t [1:0] kk(); return 8'h0; endfunction\n"
          "  function T ft(); return 3'h0; endfunction\n"
          "  function type(v) fr(); return 2'h0; endfunction\n"
          "  function int i(); return 1; endfunction\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", $left(f()), $right(f()),\n"
          "        $low(f()), $high(f()), $increment(f()), $size(f()));\n"
          "    $display(\"%0d %0d %0d %0d %0d\", $left(g()), $right(g()),\n"
          "        $low(g()), $high(g()), $increment(g()));\n"
          "    $display(\"%0d %0d %0d %0d\", $dimensions(h()), $left(h(), 2),\n"
          "        $right(h(), 2), $size(h(), 1));\n"
          "    $display(\"%0d %0d | %0d %0d %0d\", $left(k()), $right(k()),\n"
          "        $dimensions(kk()), $left(kk(), 1), $left(kk(), 2));\n"
          "    $display(\"%0d %0d | %0d %0d\", $left(ft()), $right(ft()),\n"
          "        $left(fr()), $right(fr()));\n"
          "    $display(\"%0d %0d\", $left(i()), $left(q.size()));\n"
          "  end\n"
          "endmodule\n"),
      "7 4 4 7 1 4\n0 3 0 3 -1\n2 1 2 4\n7 4 | 2 1 7\n5 3 | 9 8\n31 31\n");
}

TEST(ArrayQueryCallResult, APackageFunctionsRangeReadsThePackagesNames) {
  EXPECT_EQ(
      Query(
          "package p;\n"
          "  parameter int W = 4;\n"
          "  typedef logic [W+1:W] n_t;\n"
          "  function logic [W+3:W] f(); return 0; endfunction\n"
          "  function n_t g(); return 0; endfunction\n"
          "endpackage\n"
          "module t;\n"
          "  import p::g;\n"
          "  localparam int W = 9;\n"
          "  function p::n_t h(); return 0; endfunction\n"
          "  initial $display(\"%0d %0d %0d | %0d %0d | %0d %0d | %0d %0d\",\n"
          "      $left(p::f()), $right(p::f()), $size(p::f()),\n"
          "      $left(p::g()), $right(p::g()), $left(g()), $right(g()),\n"
          "      $left(h()), $right(h()));\n"
          "endmodule\n"),
      "7 4 4 | 5 4 | 5 4 | 5 4\n");
}

TEST(ArrayQueryCallResult, AMethodCallIsQueriedAsItsDeclaredResultType) {
  EXPECT_EQ(
      Query("class C;\n"
            "  typedef logic [5:2] t;\n"
            "  function logic [7:4] m(); return 0; endfunction\n"
            "  function t mt(); return 0; endfunction\n"
            "  static function logic [0:3] s(); return 0; endfunction\n"
            "endclass\n"
            "module top;\n"
            "  C c = new;\n"
            "  initial $display(\"%0d %0d %0d | %0d %0d | %0d %0d %0d\",\n"
            "      $left(c.m()), $right(c.m()), $size(c.m()), "
            "$left(c.mt()),\n"
            "      $right(c.mt()), $left(C::s()), $right(C::s()),\n"
            "      $increment(C::s()));\n"
            "endmodule\n"),
      "7 4 4 | 5 2 | 0 3 -1\n");
}

TEST(ArrayQueryLetOperand, ALetWithoutArgumentsIsQueriedAsItsLiteralBody) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  let L = 6'b101100;\n"
                       "  initial $display(\"%0d %0d %0d %0d %0d\", $left(L),\n"
                       "      $right(L), $size(L), $increment(L),\n"
                       "      $dimensions(L));\n"
                       "endmodule\n",
                       f),
            "5 0 6 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayQueryInnerDirection, AnElementOfAQueueOfFixedArraysKeepsItsBounds) {
  EXPECT_EQ(Query("module t;\n"
                  "  int a [$][5:2] = '{'{1, 2, 3, 4}};\n"
                  "  int b [$][2:0] = '{'{1, 2, 3}};\n"
                  "  initial begin\n"
                  "    $display(\"%0d %0d %0d %0d %0d %0d\", $left(a[0]),\n"
                  "             $right(a[0]), $low(a[0]), $high(a[0]),\n"
                  "             $increment(a[0]), $size(a[0]));\n"
                  "    $display(\"%0d %0d %0d %0d %0d %0d\", $left(b[0]),\n"
                  "             $right(b[0]), $low(b[0]), $high(b[0]),\n"
                  "             $increment(b[0]), $size(b[0]));\n"
                  "  end\n"
                  "endmodule\n"),
            "5 2 2 5 1 4\n2 0 0 2 1 3\n");
}

TEST(ArrayQuerySim, AConstantReadsAParameterWhoseTypedefHasItsOwnRange) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef logic [7:0] b_t;\n"
                       "  parameter b_t [2:0] P = 0;\n"
                       "  localparam int A = $left(P), B = $left(P, 2);\n"
                       "  localparam int C = $size(P), D = $size(P, 2);\n"
                       "  initial $display(\"%0d %0d %0d %0d\", A, B, C, D);\n"
                       "endmodule\n",
                       f),
            "2 7 3 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
