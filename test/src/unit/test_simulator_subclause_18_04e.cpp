#include <gtest/gtest.h>

#include <string>

#include "helpers_constraint_places.h"

using namespace delta;

namespace {

const char* const kAll = "16\n";

TEST(RandomMemberTypes, AnEnumerationNamedOrInPlaceDrawsItsConstants) {
  EXPECT_EQ(Held("  typedef bit [1:0] nib_t;\n"
                 "  typedef enum {X = 5, Y = 6} o_t;\n"
                 "  typedef enum {A = 2, B = 4} e_t;\n"
                 "  rand nib_t n;\n"
                 "  rand e_t e;\n"
                 "  rand enum {P = 1, Q = 3} k;\n"
                 "  constraint c { n == 2; }\n",
                 "o.n == 2 && (o.e == 2 || o.e == 4) && "
                 "(o.k == 1 || o.k == 3)"),
            kAll);
}

TEST(RandomMemberTypes, ARealIsDrawnBetweenItsBounds) {
  EXPECT_EQ(Held("  rand shortreal r;\n"
                 "  rand real q;\n"
                 "  constraint c { r > 2.0; r < 2.5; q > 3; q < 5; q != 4.0; "
                 "}\n",
                 "o.r > 2.0 && o.r < 2.75 && o.q > 3.0 && o.q < 5.0"),
            kAll);
}

TEST(RandomMemberTypes, ARealIsDrawnFromASetOfElements) {
  EXPECT_EQ(Held("  real arr[2] = '{1.5, 3.5};\n"
                 "  rand real r;\n"
                 "  constraint c { r inside {arr[0], 2.5}; }\n",
                 "o.r == 1.5 || o.r == 2.5"),
            kAll);
}

TEST(RandomArraySizes, TheSizeOfAnArrayThatIsNotRandomIsRead) {
  EXPECT_EQ(CountHeld("module t;\n"
                      "  int mq[$] = '{1, 2};\n"
                      "  class B;\n"
                      "    int q[$];\n"
                      "  endclass\n"
                      "  class C extends B;\n"
                      "    rand bit [3:0] x, y, w;\n"
                      "    randc bit [2:0] rq[$];\n"
                      "    rand bit [3:0] aa[int];\n"
                      "    constraint k { x < q.size(); y + 1 == mq.size();\n"
                      "                   rq.size() == 3; w == aa.size(); }\n"
                      "    function new();\n"
                      "      q.push_back(9);\n"
                      "      aa[4] = 0;\n"
                      "      aa[7] = 0;\n"
                      "    endfunction\n"
                      "  endclass\n"
                      "  int bad = 0;\n"
                      "  initial begin\n"
                      "    static C c = new;\n"
                      "    repeat (10) begin\n"
                      "      if (c.randomize() != 1) bad++;\n"
                      "      if (c.x != 0 || c.y != 1 || c.w != 2) bad++;\n"
                      "      if (c.rq.size() != 3) bad++;\n"
                      "    end\n"
                      "    $display(\"%0d\", bad);\n"
                      "  end\n"
                      "endmodule\n"),
            "0\n");
}

TEST(RandomArraySizes, ADrawnSizeIsReadInACallAndInAConcatenation) {
  EXPECT_EQ(Held("  rand bit [3:0] a[];\n"
                 "  rand bit [3:0] x, y;\n"
                 "  constraint c { a.size() == 3; x == $countones(a.size());\n"
                 "                 y == {a.size()} + 1; }\n",
                 "o.a.size() == 3 && o.x == 2 && o.y == 4"),
            kAll);
}

TEST(RandomArraySizes, ASizeInAnEmptyRangeFails) {
  EXPECT_EQ(Fails("  rand bit [3:0] a[];\n"
                  "  constraint c { a.size() inside {[3:1]}; }\n"),
            kAll);
}

TEST(RandomArraySizes, AnInactiveSizeConstraintLeavesTheSize) {
  EXPECT_EQ(CountHeld("class C;\n"
                      "  rand bit [3:0] a[];\n"
                      "  constraint k { a.size() == 5; }\n"
                      "endclass\n"
                      "module t;\n"
                      "  initial begin\n"
                      "    static C o = new;\n"
                      "    o.a = new[2];\n"
                      "    o.k.constraint_mode(0);\n"
                      "    void'(o.randomize());\n"
                      "    $display(\"%0d\", o.a.size());\n"
                      "    o.k.constraint_mode(1);\n"
                      "    void'(o.randomize());\n"
                      "    $display(\"%0d\", o.a.size());\n"
                      "  end\n"
                      "endmodule\n"),
            "2\n5\n");
}

TEST(RandomStructureMembers, EachDynamicMemberKeepsItsQualifier) {
  EXPECT_EQ(CountHeld("class P;\n"
                      "  typedef struct {\n"
                      "    rand bit [3:0] a[] = {1, 2};\n"
                      "    randc bit [1:0] b[] = {0, 0};\n"
                      "    int c[] = {77, 78};\n"
                      "  } s_t;\n"
                      "  typedef struct { rand int d[]; } e_t;\n"
                      "  rand s_t s;\n"
                      "  rand e_t e;\n"
                      "  constraint k { foreach (s.a[i])\n"
                      "                   s.a[i] inside {[5:9]}; }\n"
                      "endclass\n"
                      "module t;\n"
                      "  int bad = 0;\n"
                      "  bit [3:0] seen = 0;\n"
                      "  initial begin\n"
                      "    static P p = new;\n"
                      "    repeat (4) begin\n"
                      "      if (p.randomize() != 1) bad++;\n"
                      "      foreach (p.s.a[i])\n"
                      "        if (!(p.s.a[i] inside {[5:9]})) bad++;\n"
                      "      seen[p.s.b[0]] = 1;\n"
                      "    end\n"
                      "    $display(\"%0d %b %0d %0d %0d\", bad, seen,\n"
                      "             p.s.c[0], p.s.c[1], p.e.d.size());\n"
                      "  end\n"
                      "endmodule\n"),
            "0 1111 77 78 0\n");
}

TEST(RandomStructureMembers, AnArrayOfStructuresLeavesTheRestSolved) {
  EXPECT_EQ(Held("  typedef struct { rand int d[]; } s_t;\n"
                 "  rand s_t s[2];\n"
                 "  rand bit [3:0] x;\n"
                 "  constraint c { x == 3; }\n",
                 "o.x == 3"),
            kAll);
}

TEST(RandomStaticMembers, StaticContainersKeepTheirSizesAndANullHandleStays) {
  EXPECT_EQ(
      CountHeld("module t;\n"
                "  class A;\n"
                "    rand bit [3:0] v;\n"
                "  endclass\n"
                "  class C;\n"
                "    static rand A h;\n"
                "    static rand bit [3:0] q[$] = '{1, 2};\n"
                "    static rand bit [3:0] aa[string];\n"
                "    rand bit [3:0] x;\n"
                "    constraint k { x == 9; }\n"
                "    function new(); aa[\"k\"] = 3; endfunction\n"
                "  endclass\n"
                "  int bad = 0;\n"
                "  initial begin\n"
                "    static C c = new;\n"
                "    repeat (10) begin\n"
                "      if (c.randomize() != 1 || c.x != 9) bad++;\n"
                "      if (c.h != null || c.q.size() != 2) bad++;\n"
                "      if (c.aa.num() != 1 || c.aa.exists(\"k\") != 1) bad++;\n"
                "    end\n"
                "    $display(\"%0d\", bad);\n"
                "  end\n"
                "endmodule\n"),
      "0\n");
}

TEST(RandomStructureMembers, AMemberBesideANestedStructureMeetsItsConstraint) {
  EXPECT_EQ(Held("  typedef struct { rand bit [3:0] v; } in_t;\n"
                 "  typedef struct { rand in_t n; rand bit [3:0] w; } out_t;\n"
                 "  rand out_t s;\n"
                 "  constraint k { s.w == 6; }\n",
                 "o.s.w == 6"),
            kAll);
}

}  // namespace
