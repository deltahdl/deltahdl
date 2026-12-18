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

}  // namespace
