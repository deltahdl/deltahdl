#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_captured_output.h"
#include "helpers_dpi_in_process.h"
#include "simulator/dpi_arg_value.h"

using namespace delta;

namespace {

TEST(AssignmentPatternFormat, AMemberPrintsWithItsDeclaredSignedness) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  struct {\n"
                 "    int unsigned u; byte unsigned c; logic signed [7:0] l;\n"
                 "    bit [7:0] b; byte y; shortint s; int i; longint g;\n"
                 "    integer n;\n"
                 "  } v;\n"
                 "  initial begin\n"
                 "    v = '{-1, 8'hFF, -1, 8'hFF, -2, -3, -4, -5, -6};\n"
                 "    $display(\"%p\", v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "'{u:4294967295, c:255, l:-1, b:255, y:-2, s:-3, i:-4, g:-5, n:-6}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ARealMemberPrintsAsAReal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct { real r; shortreal s; realtime w; int n; }\n"
                       "      v = '{2.5, 0.5, 1.25, 3};\n"
                       "  initial $display(\"%p\", v);\n"
                       "endmodule\n",
                       f),
            "'{r:2.5, s:0.5, w:1.25, n:3}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, AnUnnamedEnumMemberValuePrintsByItsBaseType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum { LOW = -2, ZERO = 0, ONE } level_e;\n"
                       "  typedef enum { A = -5, B = -4 } other_e;\n"
                       "  struct { level_e a; level_e b; } v;\n"
                       "  level_e w;\n"
                       "  initial begin\n"
                       "    w = level_e'(A);\n"
                       "    v.a = w;\n"
                       "    v.b = LOW;\n"
                       "    $display(\"%p\", v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{a:-5, b:LOW}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ElementsOfSignedAtomTypesPrintTheirSign) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  byte y [1] = '{-2};\n"
                       "  shortint s [1] = '{-3};\n"
                       "  longint g [1] = '{-5};\n"
                       "  integer n [1] = '{-6};\n"
                       "  initial $display(\"%p %p %p %p\", y, s, g, n);\n"
                       "endmodule\n",
                       f),
            "'{-2} '{-3} '{-5} '{-6}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ATaggedUnionsValidMemberPrintsByItsOwnType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum { RED, GREEN } col_e;\n"
                       "  typedef union tagged {\n"
                       "    void None;\n"
                       "    struct { bit [4:0] a, b; } Pair;\n"
                       "    col_e Color;\n"
                       "    real Real;\n"
                       "    int Num;\n"
                       "  } u_t;\n"
                       "  u_t u;\n"
                       "  initial begin\n"
                       "    u = tagged Pair '{5'd1, 5'd2};\n"
                       "    $display(\"%p\", u);\n"
                       "    u = tagged Color GREEN;\n"
                       "    $display(\"%p\", u);\n"
                       "    u = tagged Real 2.5;\n"
                       "    $display(\"%p\", u);\n"
                       "    u = tagged Num (-7);\n"
                       "    $display(\"%p\", u);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{Pair:'{a:1, b:2}}\n"
            "'{Color:GREEN}\n"
            "'{Real:2.5}\n"
            "'{Num:-7}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, AVoidMemberPrintsUnderItsTag) {
  SimFixture f;
  const std::string kOut = RunCapture(
      "module t;\n"
      "  typedef union tagged { int Valid; void Invalid; } v_t;\n"
      "  v_t u;\n"
      "  initial begin\n"
      "    u = tagged Valid 5;\n"
      "    u = tagged Invalid;\n"
      "    $display(\"%p\", u);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(kOut.starts_with("'{Invalid:")) << kOut;
  EXPECT_TRUE(kOut.ends_with("}\n")) << kOut;
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ATaggedUnionInAStructurePrintsItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged { void Invalid; int Valid; }\n"
                       "      v_t;\n"
                       "  typedef struct { int n; v_t u; } in_t;\n"
                       "  typedef struct { in_t i; } out_t;\n"
                       "  in_t s;\n"
                       "  out_t o;\n"
                       "  initial begin\n"
                       "    s.n = 3;\n"
                       "    s.u = tagged Valid 7;\n"
                       "    o.i.n = 4;\n"
                       "    o.i.u = tagged Valid 8;\n"
                       "    $display(\"%p\", s);\n"
                       "    $display(\"%p\", o);\n"
                       "    $display(\"%p %p\", o.i, o.i.u);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{n:3, u:'{Valid:7}}\n"
            "'{i:'{n:4, u:'{Valid:8}}}\n"
            "'{n:4, u:'{Valid:8}} '{Valid:8}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ATaggedUnionInAFixedArrayPrintsItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged { void Invalid; int Valid; }\n"
                       "      v_t;\n"
                       "  v_t a [2];\n"
                       "  initial begin\n"
                       "    a[0] = tagged Valid 5;\n"
                       "    a[1] = tagged Valid (-6);\n"
                       "    $display(\"%p %p\", a, a[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{'{Valid:5}, '{Valid:-6}} '{Valid:-6}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ALocalPrintsWithoutAnEarlierLocalsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged { void Invalid; int Valid; }\n"
                       "      v_t;\n"
                       "  function automatic void first();\n"
                       "    v_t v = tagged Valid 5;\n"
                       "    $display(\"%p\", v);\n"
                       "  endfunction\n"
                       "  function automatic void second();\n"
                       "    int v = 7;\n"
                       "    $display(\"%p\", v);\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    first();\n"
                       "    second();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{Valid:5}\n7\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ASliceOfADescendingDimensionStartsAtItsLeft) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int m [3:0][1:0];\n"
                       "  initial begin\n"
                       "    foreach (m[i, j]) m[i][j] = 10 * i + j;\n"
                       "    $display(\"%p\", m[2:1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{'{21, 20}, '{11, 10}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, AClassHandleOfAnObjectDoesNotPrintNull) {
  SimFixture f;
  const std::string kOut = RunCapture(
      "module t;\n"
      "  class C;\n"
      "  endclass\n"
      "  C h;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    $display(\"%p\", h);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_GT(kOut.size(), 1U);
  EXPECT_EQ(kOut.find("null"), std::string::npos) << kOut;
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, AChandlePrintsNullOnlyWhileItIsNull) {
  int object = 0;
  SimFixture f;
  CaptureStdout();
  RunWithForeignFunctions(
      "module t;\n"
      "  import \"DPI-C\" function chandle make();\n"
      "  chandle c;\n"
      "  initial begin\n"
      "    $display(\"%p\", c);\n"
      "    c = make();\n"
      "    $display(\"%p\", c);\n"
      "  end\n"
      "endmodule\n",
      f, {{"make", [&object](std::vector<DpiArgValue>&) {
             return DpiArgValue::FromChandle(&object);
           }}});
  const std::string kOut = GetCapturedStdout();
  EXPECT_TRUE(kOut.starts_with("null\n")) << kOut;
  EXPECT_GT(kOut.size(), 6U);
  EXPECT_EQ(kOut.find("null", 1), std::string::npos) << kOut;
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, APropertyOfAHandleInAStructurePrintsItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int v = 5;\n"
                       "  endclass\n"
                       "  struct { int n; C h; } s;\n"
                       "  initial begin\n"
                       "    s.n = 3;\n"
                       "    s.h = new;\n"
                       "    $display(\"%p %p\", s.n, s.h.v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, IndexLocatorsPrintIndicesNotElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  string s [3] = '{\"a\", \"b\", \"b\"};\n"
                 "  string one [1] = '{\"b\"};\n"
                 "  int aa [int];\n"
                 "  initial begin\n"
                 "    aa[10] = 7;\n"
                 "    aa[20] = 8;\n"
                 "    $display(\"%p\",\n"
                 "             s.find_first_index(x) with (x == \"b\"));\n"
                 "    $display(\"%p\",\n"
                 "             s.find_last_index(x) with (x == \"b\"));\n"
                 "    $display(\"%p\", one.unique_index());\n"
                 "    $display(\"%p\", aa.find_index(x) with (x == 8));\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "'{1}\n'{2}\n'{0}\n'{20}\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
