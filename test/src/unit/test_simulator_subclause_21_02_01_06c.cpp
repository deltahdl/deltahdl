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
                 "    integer n; bit signed [7:0] p; reg signed [7:0] r;\n"
                 "  } v;\n"
                 "  initial begin\n"
                 "    v = '{-1, 8'hFF, -1, 8'hFF, -2, -3, -4, -5, -6, 8'hF9,\n"
                 "          8'hF8};\n"
                 "    $display(\"%p\", v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "'{u:4294967295, c:255, l:-1, b:255, y:-2, s:-3, i:-4, g:-5, n:-6, "
      "p:-7, r:-8}\n");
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

TEST(AssignmentPatternFormat, AnElementPrintsWithItsDeclaredSignedness) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int unsigned u [2];\n"
                       "  byte unsigned c [1][1];\n"
                       "  logic signed [7:0] l [1];\n"
                       "  initial begin\n"
                       "    u[0] = -1;\n"
                       "    u[1] = 7;\n"
                       "    c[0][0] = -1;\n"
                       "    l[0] = 8'hFE;\n"
                       "    $display(\"%p %p %p\", u, c, l);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{4294967295, 7} '{'{255}} '{-2}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, AnElementOfAFormalPrintsWithTheFormalsSign) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int unsigned a [1];\n"
                       "  logic signed [7:0] b [1];\n"
                       "  int unsigned q [$];\n"
                       "  function automatic void show(int unsigned u [1],\n"
                       "      logic signed [7:0] l [1], int unsigned w [$]);\n"
                       "    $display(\"%p %p %p\", u, l, w);\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    a[0] = -1;\n"
                       "    b[0] = 8'hFE;\n"
                       "    q.push_back(-3);\n"
                       "    show(a, b, q);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{4294967295} '{-2} '{4294967293}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ADynamicElementPrintsWithItsDeclaredSignedness) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int unsigned q [$];\n"
                       "  int unsigned d [];\n"
                       "  int unsigned aa [int];\n"
                       "  logic signed [7:0] sq [$];\n"
                       "  logic signed [7:0] sd [];\n"
                       "  logic signed [7:0] sa [int];\n"
                       "  initial begin\n"
                       "    q.push_back(-1);\n"
                       "    d = new[1];\n"
                       "    d[0] = -2;\n"
                       "    aa[3] = -3;\n"
                       "    sq.push_back(8'hFF);\n"
                       "    sd = new[1];\n"
                       "    sd[0] = 8'hFE;\n"
                       "    sa[4] = 8'hFD;\n"
                       "    $display(\"%p %p %p\", q, d, aa);\n"
                       "    $display(\"%p %p %p\", sq, sd, sa);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{4294967295} '{4294967294} '{3:4294967293}\n"
            "'{-1} '{-2} '{4:-3}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ASlicesElementsPrintWithTheirDeclaredSign) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int unsigned q [$];\n"
                       "  logic signed [7:0] s [$];\n"
                       "  int unsigned n [$][$];\n"
                       "  initial begin\n"
                       "    q.push_back(-1);\n"
                       "    q.push_back(5);\n"
                       "    s.push_back(8'hFE);\n"
                       "    n.push_back(q);\n"
                       "    n[0].push_back(-3);\n"
                       "    $display(\"%p %p\", q[0:1], s[0:0]);\n"
                       "    $display(\"%p %p\", n[0][1:2], n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{4294967295, 5} '{-2}\n"
            "'{5, 4294967293} '{'{4294967295, 5, 4294967293}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, APropertysElementsPrintWithTheirDeclaredSign) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int unsigned a [1];\n"
                       "    int unsigned q [$];\n"
                       "    logic signed [7:0] s [int];\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    c.a[0] = -1;\n"
                       "    c.q.push_back(-2);\n"
                       "    c.s[6] = 8'hFD;\n"
                       "    $display(\"%p %p %p\", c.a, c.q, c.s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{4294967295} '{4294967294} '{6:-3}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, AnUnnamedEnumElementValuePrintsByItsBaseType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum { LOW = -2, ZERO = 0, ONE } level_e;\n"
                       "  typedef enum logic [7:0] { P = 1, Q = 2 } wide_e;\n"
                       "  level_e a [2];\n"
                       "  level_e q [$];\n"
                       "  wide_e w [1];\n"
                       "  initial begin\n"
                       "    a[0] = level_e'(32'hFFFF_FFFB);\n"
                       "    a[1] = LOW;\n"
                       "    q.push_back(level_e'(32'hFFFF_FFFC));\n"
                       "    w[0] = wide_e'(-1);\n"
                       "    $display(\"%p %p %p\", a, q, w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{-5, LOW} '{-4} '{255}\n");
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

constexpr const char* kNestedTypes =
    "  typedef union tagged { int X; int Y; } in_t;\n"
    "  typedef struct { int n; in_t u; } rec_t;\n"
    "  typedef struct { in_t u; } hold_t;\n"
    "  typedef struct { in_t w; hold_t h; } deep_t;\n"
    "  typedef union tagged {\n"
    "    int Plain; rec_t Rec; deep_t Deep; in_t In;\n"
    "  } out_t;\n";

TEST(AssignmentPatternFormat, AStringTheTagMakesValidPrintsInQuotes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged { string S; int N; } u_t;\n"
                       "  typedef struct { int n; u_t u; } s_t;\n"
                       "  u_t v;\n"
                       "  u_t i = tagged S \"set at its declaration\";\n"
                       "  u_t a [1];\n"
                       "  s_t s;\n"
                       "  initial begin\n"
                       "    v = tagged S \"switch10\";\n"
                       "    $display(\"%p %p\", v, i);\n"
                       "    a[0] = tagged S \"in an array\";\n"
                       "    $display(\"%p %p\", a, a[0]);\n"
                       "    s = '{1, tagged S \"in a structure\"};\n"
                       "    $display(\"%p\", s);\n"
                       "    s.u = tagged S \"as a member\";\n"
                       "    $display(\"%p\", s.u);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{S:\"switch10\"} '{S:\"set at its declaration\"}\n"
            "'{'{S:\"in an array\"}} '{S:\"in an array\"}\n"
            "'{n:1, u:'{S:\"in a structure\"}}\n"
            "'{S:\"as a member\"}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ATaggedUnionInAnyKindOfArrayPrintsItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged { int X; int Y; } v_t;\n"
                       "  v_t v = tagged X 0;\n"
                       "  v_t q [$];\n"
                       "  v_t d [];\n"
                       "  v_t m [string];\n"
                       "  v_t n [int];\n"
                       "  initial begin\n"
                       "    repeat (3) q.push_back(v);\n"
                       "    q[0] = tagged Y 1;\n"
                       "    q[1] = tagged X 2;\n"
                       "    q[2] = tagged Y 3;\n"
                       "    $display(\"%p %p %p\", q, q[2], q[1:$]);\n"
                       "    d = new[2];\n"
                       "    d[0] = tagged Y 4;\n"
                       "    d[1] = tagged X 5;\n"
                       "    $display(\"%p %p %p\", d, d[0], d[0:0]);\n"
                       "    m[\"left_elements\"] = tagged Y 6;\n"
                       "    m[\"some_elements\"] = tagged X 7;\n"
                       "    $display(\"%p %p\", m, m[\"left_elements\"]);\n"
                       "    n[-3] = tagged Y 8;\n"
                       "    n[4] = tagged X 9;\n"
                       "    $display(\"%p %p\", n, n[-3]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{'{Y:1}, '{X:2}, '{Y:3}} '{Y:3} '{'{X:2}, '{Y:3}}\n"
            "'{'{Y:4}, '{X:5}} '{Y:4} '{'{Y:4}}\n"
            "'{\"left_elements\":'{Y:6}, \"some_elements\":'{X:7}} '{Y:6}\n"
            "'{-3:'{Y:8}, 4:'{X:9}} '{Y:8}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ASliceOfTaggedUnionsPrintsEachElementsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged { int X; int Y; } v_t;\n"
                       "  v_t a [3];\n"
                       "  v_t b [2:0];\n"
                       "  int i = 1;\n"
                       "  initial begin\n"
                       "    a[0] = tagged X 1;\n"
                       "    a[1] = tagged Y 2;\n"
                       "    a[2] = tagged X 3;\n"
                       "    b[0] = tagged Y 4;\n"
                       "    b[1] = tagged X 5;\n"
                       "    b[2] = tagged Y 6;\n"
                       "    $display(\"%p\", a[1:2]);\n"
                       "    $display(\"%p\", b[1:0]);\n"
                       "    $display(\"%p\", a[i +: 1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{'{Y:2}, '{X:3}}\n"
            "'{'{X:5}, '{Y:4}}\n"
            "'{'{Y:2}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, APartSelectOfAVectorPrintsAsItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] w = 8'hA5;\n"
                       "  struct { logic [7:0] b; } s = '{8'h3C};\n"
                       "  initial $display(\"%p %p\", w[7:4], s.b[3:0]);\n"
                       "endmodule\n",
                       f),
            "10 12\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ATaggedUnionInsideTheValidMemberPrintsItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string("module t;\n") + kNestedTypes +
                           "  out_t v;\n"
                           "  initial begin\n"
                           "    v = tagged Rec '{1, tagged Y 2};\n"
                           "    $display(\"%p %p\", v, v.Rec.u);\n"
                           "    v = tagged Rec '{u: tagged X 3, n: 4};\n"
                           "    $display(\"%p\", v);\n"
                           "    v = tagged Rec '{in_t: tagged Y 5, int: 6};\n"
                           "    $display(\"%p\", v);\n"
                           "    v = tagged Deep '{default: tagged Y 7};\n"
                           "    $display(\"%p\", v);\n"
                           "    v = tagged Deep '{tagged X 8, '{tagged Y 9}};\n"
                           "    $display(\"%p\", v);\n"
                           "    v = tagged In (tagged Y 10);\n"
                           "    $display(\"%p\", v);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "'{Rec:'{n:1, u:'{Y:2}}} '{Y:2}\n"
            "'{Rec:'{n:4, u:'{X:3}}}\n"
            "'{Rec:'{n:6, u:'{Y:5}}}\n"
            "'{Deep:'{w:'{Y:7}, h:'{u:'{Y:7}}}}\n"
            "'{Deep:'{w:'{X:8}, h:'{u:'{Y:9}}}}\n"
            "'{In:'{Y:10}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ACopiedTaggedUnionPrintsWithItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string("module t;\n") + kNestedTypes +
                           "  in_t i, j;\n"
                           "  rec_t s, s2;\n"
                           "  deep_t d, d2;\n"
                           "  out_t v, v2;\n"
                           "  initial begin\n"
                           "    i = tagged Y 3;\n"
                           "    s = '{4, i};\n"
                           "    s2 = '{5, s.u};\n"
                           "    $display(\"%p %p\", s, s2);\n"
                           "    j = tagged X 6;\n"
                           "    d = '{j, hold_t'{i}};\n"
                           "    d2 = '{i, d.h};\n"
                           "    $display(\"%p %p\", d, d2);\n"
                           "    s2 = s;\n"
                           "    v = tagged Rec s2;\n"
                           "    v2 = v;\n"
                           "    j = d.h.u;\n"
                           "    $display(\"%p %p\", v2, j);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "'{n:4, u:'{Y:3}} '{n:5, u:'{Y:3}}\n"
            "'{w:'{X:6}, h:'{u:'{Y:3}}} '{w:'{Y:3}, h:'{u:'{Y:3}}}\n"
            "'{Rec:'{n:4, u:'{Y:3}}} '{Y:3}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ATaggedUnionInAPropertyPrintsItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string("module t;\n") + kNestedTypes +
                           "  class C;\n"
                           "    in_t cu;\n"
                           "    rec_t cs;\n"
                           "    function void fill(int k);\n"
                           "      cu = tagged Y k;\n"
                           "      cs = '{k, cu};\n"
                           "    endfunction\n"
                           "  endclass\n"
                           "  C c;\n"
                           "  in_t i;\n"
                           "  rec_t s;\n"
                           "  initial begin\n"
                           "    c = new;\n"
                           "    c.fill(4);\n"
                           "    $display(\"%p %p\", c.cu, c.cs);\n"
                           "    s = '{5, c.cu};\n"
                           "    i = c.cu;\n"
                           "    $display(\"%p %p\", s, i);\n"
                           "    c.cs = '{6, tagged X 7};\n"
                           "    c.cu = tagged X 8;\n"
                           "    $display(\"%p %p\", c.cu, c.cs);\n"
                           "    c.cu = i;\n"
                           "    c.cs = s;\n"
                           "    s = '{9, tagged X 10};\n"
                           "    s = c.cs;\n"
                           "    $display(\"%p %p %p\", c.cu, c.cs, s);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "'{Y:4} '{n:4, u:'{Y:4}}\n"
            "'{n:5, u:'{Y:4}} '{Y:4}\n"
            "'{X:8} '{n:6, u:'{X:7}}\n"
            "'{Y:4} '{n:5, u:'{Y:4}} '{n:5, u:'{Y:4}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ATaggedUnionSetFromAnotherScopePrintsItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string("package pk;\n") + kNestedTypes +
                           "  rec_t pv;\n"
                           "endpackage\n"
                           "module leaf;\n"
                           "  pk::rec_t lv;\n"
                           "  initial #2 $display(\"%p\", lv);\n"
                           "endmodule\n"
                           "module t;\n"
                           "  leaf u1();\n"
                           "  pk::in_t i;\n"
                           "  initial begin\n"
                           "    pk::pv = '{1, tagged Y 2};\n"
                           "    u1.lv = '{3, tagged Y 4};\n"
                           "    i = pk::pv.u;\n"
                           "    $display(\"%p %p\", pk::pv, i);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "'{n:1, u:'{Y:2}} '{Y:2}\n"
            "'{n:3, u:'{Y:4}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, AnElementOrABitOfASingularTypePrintsItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a [2] = '{3, -4};\n"
                       "  byte unsigned m [2][2] = '{'{1, 2}, '{200, 4}};\n"
                       "  string s [2] = '{\"b\", \"abc\"};\n"
                       "  logic [7:0] w = 8'h08;\n"
                       "  initial begin\n"
                       "    $display(\"%p %p %p\", a[1], m[1][0], s[1]);\n"
                       "    $display(\"%p %p\", w[3], w[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "-4 200 \"abc\"\n"
            "1 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, AnUntaggedUnionInAStructurePrintsItsFirstMember) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union { int a; int b; } p_t;\n"
                       "  typedef struct { int n; p_t u; } t_t;\n"
                       "  p_t ua [1];\n"
                       "  t_t ta [1];\n"
                       "  t_t t;\n"
                       "  initial begin\n"
                       "    ua[0].a = 6;\n"
                       "    t = '{1, ua[0]};\n"
                       "    $display(\"%p\", t);\n"
                       "    ta[0] = '{2, ua[0]};\n"
                       "    t = ta[0];\n"
                       "    $display(\"%p\", t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{n:1, u:'{a:6}}\n"
            "'{n:2, u:'{a:6}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, AMemberOfAnElementOfAMemberPrintsItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct { logic a; logic b; } two;
  typedef struct { two v [2]; } whole;
  whole s;
  initial begin
    s.v[0].b = 0;
    s.v[1].b = 1;
    $display("%p %p", s.v[0].b, s.v[1].b);
  end
endmodule
)",
                       f),
            "0 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
