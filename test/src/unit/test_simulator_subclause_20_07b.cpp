#include <gtest/gtest.h>

#include <string>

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

}  // namespace
