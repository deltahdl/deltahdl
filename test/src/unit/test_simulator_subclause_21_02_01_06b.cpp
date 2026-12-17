#include <gtest/gtest.h>

#include <cstdio>
#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_temp_file.h"

using namespace delta;

namespace {

TEST(AssignmentPatternFormat,
     DISABLED_AFixedArrayPropertyPrintsInsideItsOwnMethod) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int a[2];\n"
                       "    function void show();\n"
                       "      a = '{1, 2};\n"
                       "      $display(\"%p\", a);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C h = new;\n"
                       "  initial h.show();\n"
                       "endmodule\n",
                       f),
            "'{1, 2}\n");
}

TEST(AssignmentPatternFormat, AFixedArrayPropertyPrintsThroughAHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int a[2];\n"
                       "  endclass\n"
                       "  C h = new;\n"
                       "  initial begin\n"
                       "    h.a = '{1, 2};\n"
                       "    $display(\"%p\", h.a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{1, 2}\n");
}

TEST(AssignmentPatternFormat,
     DISABLED_ADynamicArrayPropertyPrintsInsideItsOwnMethod) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int a[];\n"
                       "    function void show();\n"
                       "      a = '{1, 2};\n"
                       "      $display(\"%p\", a);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C h = new;\n"
                       "  initial h.show();\n"
                       "endmodule\n",
                       f),
            "'{1, 2}\n");
}

TEST(AssignmentPatternFormat, ADynamicArrayPropertyPrintsThroughAHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int a[];\n"
                       "  endclass\n"
                       "  C h = new;\n"
                       "  initial begin\n"
                       "    h.a = '{1, 2};\n"
                       "    $display(\"%p\", h.a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{1, 2}\n");
}

TEST(AssignmentPatternFormat,
     DISABLED_AQueueArrayPropertyPrintsInsideItsOwnMethod) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int a[$];\n"
                       "    function void show();\n"
                       "      a = {1, 2};\n"
                       "      $display(\"%p\", a);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C h = new;\n"
                       "  initial h.show();\n"
                       "endmodule\n",
                       f),
            "'{1, 2}\n");
}

TEST(AssignmentPatternFormat, AQueueArrayPropertyPrintsThroughAHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int a[$];\n"
                       "  endclass\n"
                       "  C h = new;\n"
                       "  initial begin\n"
                       "    h.a = {1, 2};\n"
                       "    $display(\"%p\", h.a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{1, 2}\n");
}

TEST(AssignmentPatternFormat,
     DISABLED_ATypedAssignmentPatternPrintsAsAPattern) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} s_t;\n"
                       "  function s_t mk();\n"
                       "    return '{1, 2};\n"
                       "  endfunction\n"
                       "  s_t v = '{1, 2};\n"
                       "  bit c = 1;\n"
                       "  initial $display(\"%p\", s_t'{1, 2});\n"
                       "endmodule\n",
                       f),
            "'{a:1, b:2}\n");
}

TEST(AssignmentPatternFormat,
     DISABLED_ATypedAssignmentPatternPrintsAsAPatternThroughSformatfAndWrite) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} s_t;\n"
                       "  function s_t mk();\n"
                       "    return '{1, 2};\n"
                       "  endfunction\n"
                       "  s_t v = '{1, 2};\n"
                       "  bit c = 1;\n"
                       "  initial begin\n"
                       "    $write(\"%p|\", s_t'{1, 2});\n"
                       "    $display(\"%s\", $sformatf(\"%p\", s_t'{1, 2}));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{a:1, b:2}|'{a:1, b:2}\n");
}

TEST(AssignmentPatternFormat, DISABLED_ACastPrintsAsAPattern) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} s_t;\n"
                       "  function s_t mk();\n"
                       "    return '{1, 2};\n"
                       "  endfunction\n"
                       "  s_t v = '{1, 2};\n"
                       "  bit c = 1;\n"
                       "  initial $display(\"%p\", s_t'(v));\n"
                       "endmodule\n",
                       f),
            "'{a:1, b:2}\n");
}

TEST(AssignmentPatternFormat,
     DISABLED_ACastPrintsAsAPatternThroughSformatfAndWrite) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} s_t;\n"
                       "  function s_t mk();\n"
                       "    return '{1, 2};\n"
                       "  endfunction\n"
                       "  s_t v = '{1, 2};\n"
                       "  bit c = 1;\n"
                       "  initial begin\n"
                       "    $write(\"%p|\", s_t'(v));\n"
                       "    $display(\"%s\", $sformatf(\"%p\", s_t'(v)));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{a:1, b:2}|'{a:1, b:2}\n");
}

TEST(AssignmentPatternFormat, DISABLED_AFunctionCallPrintsAsAPattern) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} s_t;\n"
                       "  function s_t mk();\n"
                       "    return '{1, 2};\n"
                       "  endfunction\n"
                       "  s_t v = '{1, 2};\n"
                       "  bit c = 1;\n"
                       "  initial $display(\"%p\", mk());\n"
                       "endmodule\n",
                       f),
            "'{a:1, b:2}\n");
}

TEST(AssignmentPatternFormat,
     DISABLED_AFunctionCallPrintsAsAPatternThroughSformatfAndWrite) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} s_t;\n"
                       "  function s_t mk();\n"
                       "    return '{1, 2};\n"
                       "  endfunction\n"
                       "  s_t v = '{1, 2};\n"
                       "  bit c = 1;\n"
                       "  initial begin\n"
                       "    $write(\"%p|\", mk());\n"
                       "    $display(\"%s\", $sformatf(\"%p\", mk()));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{a:1, b:2}|'{a:1, b:2}\n");
}

TEST(AssignmentPatternFormat, DISABLED_AConditionalPrintsAsAPattern) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} s_t;\n"
                       "  function s_t mk();\n"
                       "    return '{1, 2};\n"
                       "  endfunction\n"
                       "  s_t v = '{1, 2};\n"
                       "  bit c = 1;\n"
                       "  initial $display(\"%p\", c ? v : mk());\n"
                       "endmodule\n",
                       f),
            "'{a:1, b:2}\n");
}

TEST(AssignmentPatternFormat,
     DISABLED_AConditionalPrintsAsAPatternThroughSformatfAndWrite) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct {int a; int b;} s_t;\n"
                 "  function s_t mk();\n"
                 "    return '{1, 2};\n"
                 "  endfunction\n"
                 "  s_t v = '{1, 2};\n"
                 "  bit c = 1;\n"
                 "  initial begin\n"
                 "    $write(\"%p|\", c ? v : mk());\n"
                 "    $display(\"%s\", $sformatf(\"%p\", c ? v : mk()));\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "'{a:1, b:2}|'{a:1, b:2}\n");
}

TEST(AssignmentPatternFormat,
     DISABLED_AnExpressionAggregatePrintsAsAPatternThroughFdisplay) {
  SimFixture f;
  std::string path = "/tmp/deltahdl_t21020106b_fdisplay.txt";
  RunCapture(
      "module t;\n"
      "  typedef struct {int a; int b;} s_t;\n"
      "  function s_t mk();\n"
      "    return '{1, 2};\n"
      "  endfunction\n"
      "  integer fd;\n"
      "  initial begin\n"
      "    fd = $fopen(\"" +
          path +
          "\", \"w\");\n"
          "    $fdisplay(fd, \"%p\", mk());\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  std::string text = SlurpFile(path);
  std::remove(path.c_str());
  EXPECT_EQ(text, "'{a:1, b:2}\n");
}

TEST(AssignmentPatternFormat, AnUnpackedUntaggedUnionPrintsItsFirstMember) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  union { int a; shortint b; } u;\n"
                       "  initial begin\n"
                       "    u.a = 7;\n"
                       "    $display(\"%p\", u);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{a:7}\n");
}

TEST(AssignmentPatternFormat, DISABLED_APackedUnionPrintsUnformatted) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  union packed { byte a; byte b; } u;\n"
                       "  initial begin\n"
                       "    u.a = 8'd5;\n"
                       "    $display(\"%p\", u);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5\n");
}

TEST(AssignmentPatternFormat,
     OutputOverTheLimitIsWholeOrTruncatedWithAWarning) {
  for (const char* spec : {"%p", "%0p"}) {
    SimFixture f;
    std::string out =
        RunCapture(std::string("module t;\n"
                               "  int a[400];\n"
                               "  initial begin\n"
                               "    foreach (a[i]) a[i] = 1000000 + i;\n"
                               "    $display(\"") +
                       spec +
                       "\", a);\n"
                       "  end\n"
                       "endmodule\n",
                   f);
    bool whole = out.find("1000399") != std::string::npos;
    bool truncated = out.size() >= 1024 && WarningCount(f.diag) > 0;
    EXPECT_TRUE(whole || truncated) << spec << " " << out.size();
    EXPECT_GT(out.size(), 1024u) << spec;
  }
}

TEST(AssignmentPatternFormat, DISABLED_AStringLiteralPrintsQuoted) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  initial $display(\"%p\", \"hi\");\n"
                       "endmodule\n",
                       f),
            "\"hi\"\n");
}

TEST(AssignmentPatternFormat, DISABLED_ANullEventPrintsNull) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  event e;\n"
                       "  initial begin\n"
                       "    e = null;\n"
                       "    $display(\"%p\", e);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "null\n");
}

TEST(AssignmentPatternFormat, ANullInterfaceClassHandlePrintsNull) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  interface class I;\n"
                       "  endclass\n"
                       "  I h;\n"
                       "  initial $display(\"%p\", h);\n"
                       "endmodule\n",
                       f),
            "null\n");
}

TEST(AssignmentPatternFormat, AnArrayReachedThroughASelectPrintsAsAPattern) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int q_t [$];\n"
          "  int m [2][$];\n"
          "  int n [2][];\n"
          "  q_t qa [2];\n"
          "  int mq [2][$][$];\n"
          "  int qq [$][$];\n"
          "  int aq [int][$];\n"
          "  int two [3][2];\n"
          "  int three [2][2][2];\n"
          "  function automatic void show(int a [2][$]);\n"
          "    $display(\"%p\", a);\n"
          "  endfunction\n"
          "  initial begin\n"
          "    m[0].push_back(1);\n"
          "    m[1].push_back(5);\n"
          "    m[1].push_back(6);\n"
          "    n[0] = new[1];\n"
          "    n[0][0] = 2;\n"
          "    n[1] = new[2];\n"
          "    n[1][0] = 3;\n"
          "    n[1][1] = 4;\n"
          "    qa[0].push_back(7);\n"
          "    qa[1].push_back(8);\n"
          "    mq[0].push_back('{1});\n"
          "    mq[1].push_back('{2, 3});\n"
          "    qq.push_back('{1, 2});\n"
          "    qq.push_back('{3});\n"
          "    aq[4].push_back(9);\n"
          "    two[1][0] = 4;\n"
          "    two[1][1] = 5;\n"
          "    three[1][0][1] = 6;\n"
          "    three[1][1][0] = 7;\n"
          "    $display(\"%p %p %p\", m, n, qa);\n"
          "    $display(\"%p\", mq);\n"
          "    $display(\"%p %p %p\", m[1], qq[1], aq[4]);\n"
          "    $display(\"%p %p %p\", two[1], three[1], three[1][0]);\n"
          "    $display(\"%p %p %p\", m[0:1], two[0:1], qq[0:1]);\n"
          "    $display(\"%p %p %p\", two[1][0:1], three[1][0:1], qq[1:5]);\n"
          "    show(m);\n"
          "  end\n"
          "endmodule\n",
          f),
      "'{'{1}, '{5, 6}} '{'{2}, '{3, 4}} '{'{7}, '{8}}\n"
      "'{'{'{1}}, '{'{2, 3}}}\n"
      "'{5, 6} '{3} '{9}\n"
      "'{4, 5} '{'{0, 6}, '{7, 0}} '{0, 6}\n"
      "'{'{1}, '{5, 6}} '{'{0, 0}, '{4, 5}} '{'{1, 2}, '{3}}\n"
      "'{4, 5} '{'{0, 6}, '{7, 0}} '{'{3}}\n"
      "'{'{1}, '{5, 6}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat, ASliceOfAnElementQueuePrintsAsAPattern) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int m [2][$];\n"
                       "  int qq [$][$];\n"
                       "  int aq [int][$];\n"
                       "  initial begin\n"
                       "    m[1].push_back(5);\n"
                       "    m[1].push_back(6);\n"
                       "    m[1].push_back(7);\n"
                       "    qq.push_back('{1, 2});\n"
                       "    qq.push_back('{3, 4, 8});\n"
                       "    aq[4].push_back(9);\n"
                       "    aq[4].push_back(10);\n"
                       "    $display(\"%p %p %p\", m[1][0:1], m[1][1:$], "
                       "m[1][-1:0]);\n"
                       "    $display(\"%p %p %p\", qq[1][1:5], qq[0][1:1], "
                       "aq[4][1:2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{5, 6} '{6, 7} '{5}\n"
            "'{4, 8} '{2} '{10}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternFormat,
     AnAssociativeArrayPropertyPrintsItsEntriesThroughAHandle) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    int aa [string];\n"
                 "    int ai [int];\n"
                 "    static int sa [int];\n"
                 "  endclass\n"
                 "  C c;\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    c.aa[\"k\"] = 7;\n"
                 "    c.aa[\"a\"] = 1;\n"
                 "    c.ai[9] = 1;\n"
                 "    c.ai[3] = 5;\n"
                 "    C::sa[2] = 4;\n"
                 "    $display(\"%p %p %p %p\", c.aa, c.ai, C::sa, c.sa);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "'{\"a\":1, \"k\":7} '{3:5, 9:1} '{2:4} '{2:4}\n");
}

TEST(AssignmentPatternFormat,
     AMultidimensionalArrayPropertyPrintsEachDimensionThroughAHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int m2 [2][2];\n"
                       "    int md [2:1][0:2];\n"
                       "    static int s2 [1][2];\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    c.m2[1][0] = 3;\n"
                       "    c.md[2][1] = 4;\n"
                       "    c.md[1][2] = 5;\n"
                       "    C::s2[0][1] = 6;\n"
                       "    $display(\"%p %p\", c.m2, c.md);\n"
                       "    $display(\"%p %p\", C::s2, c.s2);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{'{0, 0}, '{3, 0}} '{'{0, 4, 0}, '{0, 0, 5}}\n"
            "'{'{0, 6}} '{'{0, 6}}\n");
}

}  // namespace
