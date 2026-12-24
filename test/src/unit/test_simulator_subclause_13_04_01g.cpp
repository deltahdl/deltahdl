#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

void ExpectPrinted(const std::string& src, const std::string& expected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), expected) << src;
  EXPECT_FALSE(f.diag.HasErrors()) << src;
}

TEST(NestedArrayReturnSim, EveryRowComesBackWhateverKindTheDimensionsAre) {
  for (const char* dims : {"[$][$]", "[][]", "[][$]", "[$][]"}) {
    ExpectPrinted(
        "module t;\n"
        "  typedef int rows_t " +
            std::string(dims) +
            ";\n"
            "  rows_t kept, r;\n"
            "  function automatic rows_t by_return();\n"
            "    return '{'{1, 2}, '{3}};\n"
            "  endfunction\n"
            "  function automatic rows_t by_name();\n"
            "    by_name = '{'{4}, '{5, 6, 7}};\n"
            "  endfunction\n"
            "  function automatic rows_t copy_of_kept();\n"
            "    return kept;\n"
            "  endfunction\n"
            "  function automatic int pick(rows_t a);\n"
            "    return a[1].size() * 10 + a[1][2];\n"
            "  endfunction\n"
            "  rows_t at_module = by_return();\n"
            "  initial begin\n"
            "    automatic rows_t own = by_name();\n"
            "    r = by_return();\n"
            "    $display(\"%p %0d %0d\", r, r.size(), r[0].size());\n"
            "    r = by_name();\n"
            "    $display(\"%p %0d %0d\", r, r.size(), r[1][2]);\n"
            "    $display(\"%p %p\", at_module, own);\n"
            "    $display(\"%0d\", pick(by_name()));\n"
            "    kept = '{'{8}, '{9, 10}};\n"
            "    r = copy_of_kept();\n"
            "    r[1][0] = 99;\n"
            "    $display(\"%p %p\", r, kept);\n"
            "  end\n"
            "endmodule\n",
        "'{'{1, 2}, '{3}} 2 2\n"
        "'{'{4}, '{5, 6, 7}} 2 7\n"
        "'{'{1, 2}, '{3}} '{'{4}, '{5, 6, 7}}\n"
        "37\n"
        "'{'{8}, '{99, 10}} '{'{8}, '{9, 10}}\n");
  }
}

TEST(NestedArrayReturnSim, NewTakesTheRowsOfACall) {
  for (const char* dims : {"[][]", "[][$]"}) {
    ExpectPrinted(
        "module t;\n"
        "  typedef int rows_t " +
            std::string(dims) +
            ";\n"
            "  function automatic rows_t f();\n"
            "    return '{'{1, 2}, '{3}};\n"
            "  endfunction\n"
            "  rows_t d;\n"
            "  rows_t e = new[2](f());\n"
            "  initial begin\n"
            "    d = new[3](f());\n"
            "    $display(\"%0d %p %0d\", d.size(), d[0], d[2].size());\n"
            "    d = new[1](f());\n"
            "    $display(\"%p %p\", d, e);\n"
            "  end\n"
            "endmodule\n",
        "3 '{1, 2} 0\n"
        "'{'{1, 2}} '{'{1, 2}, '{3}}\n");
  }
}

TEST(NestedArrayReturnSim, MethodsAndFunctionsOfEveryPlaceGiveTheirRows) {
  ExpectPrinted(
      "typedef int rows_t [$][$];\n"
      "package pk;\n"
      "  function automatic rows_t pf(int n);\n"
      "    return '{'{n, n + 1}, '{n + 2}};\n"
      "  endfunction\n"
      "endpackage\n"
      "class C;\n"
      "  int kept [$][$] = '{'{1}, '{2, 3}};\n"
      "  function rows_t m();\n"
      "    return kept;\n"
      "  endfunction\n"
      "  static function rows_t s(int n);\n"
      "    s.push_back('{n});\n"
      "    s[0].push_back(n + 1);\n"
      "  endfunction\n"
      "  function int own();\n"
      "    rows_t r;\n"
      "    r = m();\n"
      "    return r[1].size() * 10 + r[1][1];\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  function rows_t plain();\n"
      "    return '{'{7}, '{8, 9}};\n"
      "  endfunction\n"
      "  C o = new;\n"
      "  rows_t r;\n"
      "  initial begin\n"
      "    r = o.m();\n"
      "    r[0][0] = 50;\n"
      "    $display(\"%p %p\", r, o.kept);\n"
      "    r = C::s(4); $display(\"%p\", r);\n"
      "    r = pk::pf(6); $display(\"%p\", r);\n"
      "    r = plain(); $display(\"%p\", r);\n"
      "    $display(\"%0d\", o.own());\n"
      "  end\n"
      "endmodule\n",
      "'{'{50}, '{2, 3}} '{'{1}, '{2, 3}}\n"
      "'{'{4, 5}}\n"
      "'{'{6, 7}, '{8}}\n"
      "'{'{7}, '{8, 9}}\n"
      "23\n");
}

TEST(NestedArrayReturnSim, ARowOrASizeIsReadFromTheCall) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int rows_t [$][$];\n"
      "  int calls, x;\n"
      "  int q [$];\n"
      "  logic [1:0] u = 2'bx1;\n"
      "  function automatic rows_t f();\n"
      "    calls++;\n"
      "    return '{'{1, 2, 3}, '{4}};\n"
      "  endfunction\n"
      "  task show();\n"
      "    $display(\"%0d %p %0d\", x, q, calls);\n"
      "    calls = 0;\n"
      "  endtask\n"
      "  initial begin\n"
      "    x = f()[1].size(); show();\n"
      "    x = f().size(); show();\n"
      "    q = f()[0]; show();\n"
      "    q = f()[5]; show();\n"
      "    q = f()[1]; show();\n"
      "    q = f()[u]; show();\n"
      "  end\n"
      "endmodule\n",
      "1 '{} 1\n"
      "2 '{} 1\n"
      "2 '{1, 2, 3} 1\n"
      "2 '{} 1\n"
      "2 '{4} 1\n"
      "2 '{} 1\n");
}

TEST(NestedArrayReturnSim, AFixedSizeArrayTakesAsManyRows) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int rows_t [$][$];\n"
      "  typedef int pairs_t [$][2];\n"
      "  function automatic rows_t f();\n"
      "    return '{'{1, 2, 3}, '{4}};\n"
      "  endfunction\n"
      "  function automatic pairs_t g();\n"
      "    return '{'{5, 6}, '{7, 8}};\n"
      "  endfunction\n"
      "  int up [2][$], down [1:0][$];\n"
      "  int m [2][2];\n"
      "  int w [$][2];\n"
      "  initial begin\n"
      "    up = f(); $display(\"%p\", up);\n"
      "    down = f(); $display(\"%p %p\", down[1], down[0]);\n"
      "    m = g(); $display(\"%p\", m);\n"
      "    w = g(); $display(\"%p\", w);\n"
      "  end\n"
      "endmodule\n",
      "'{'{1, 2, 3}, '{4}}\n"
      "'{1, 2, 3} '{4}\n"
      "'{'{5, 6}, '{7, 8}}\n"
      "'{'{5, 6}, '{7, 8}}\n");
}

TEST(NestedArrayReturnSim, AFixedSizeArrayOfAnotherSizeKeepsItsRows) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int rows_t [$][$];\n"
                       "  function automatic rows_t f();\n"
                       "    return '{'{1, 2, 3}, '{4}};\n"
                       "  endfunction\n"
                       "  int three [3][$];\n"
                       "  initial begin\n"
                       "    three[0] = '{9};\n"
                       "    three = f();\n"
                       "    $display(\"%p\", three);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{'{9}, '{}, '{}}\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 9, "7.6"));
}

TEST(NestedArrayReturnSim, AnItemOfAConcatenationGivesTheRowsOfItsCall) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int rows_t [$][$];\n"
      "  typedef int pairs_t [$][2];\n"
      "  function automatic rows_t f(int n);\n"
      "    return '{'{n, n + 1}, '{n + 2}};\n"
      "  endfunction\n"
      "  function automatic pairs_t g();\n"
      "    return '{'{5, 6}, '{7, 8}};\n"
      "  endfunction\n"
      "  int one [$] = '{9};\n"
      "  int pair [2] = '{9, 10};\n"
      "  bit c = 1;\n"
      "  rows_t r;\n"
      "  pairs_t w;\n"
      "  initial begin\n"
      "    r = {f(1), one}; $display(\"%p\", r);\n"
      "    r = {one, f(1), f(4)}; $display(\"%p\", r);\n"
      "    r = {c ? f(6) : f(1), one}; $display(\"%p\", r);\n"
      "    r = {f(1)[0], one}; $display(\"%p\", r);\n"
      "    w = {g(), pair}; $display(\"%p\", w);\n"
      "  end\n"
      "endmodule\n",
      "'{'{1, 2}, '{3}, '{9}}\n"
      "'{'{9}, '{1, 2}, '{3}, '{4, 5}, '{6}}\n"
      "'{'{6, 7}, '{8}, '{9}}\n"
      "'{'{1, 2}, '{9}}\n"
      "'{'{5, 6}, '{7, 8}, '{9, 10}}\n");
}

TEST(NestedArrayReturnSim, ARowOfAThreeDimensionalResultKeepsItsOwnRows) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int cube_t [2][2][3];\n"
      "  function automatic cube_t f();\n"
      "    return '{'{'{1, 2, 3}, '{4, 5, 6}},\n"
      "             '{'{7, 8, 9}, '{10, 11, 12}}};\n"
      "  endfunction\n"
      "  int last [3] = '{13, 14, 15};\n"
      "  int w [$][3];\n"
      "  int m [2][3];\n"
      "  initial begin\n"
      "    w = f()[1]; $display(\"%p\", w);\n"
      "    w = {f()[0], last}; $display(\"%p\", w);\n"
      "    m = f()[1]; $display(\"%p\", m);\n"
      "    w = f()[2]; $display(\"%p\", w);\n"
      "  end\n"
      "endmodule\n",
      "'{'{7, 8, 9}, '{10, 11, 12}}\n"
      "'{'{1, 2, 3}, '{4, 5, 6}, '{13, 14, 15}}\n"
      "'{'{7, 8, 9}, '{10, 11, 12}}\n"
      "'{'{0, 0, 0}, '{0, 0, 0}}\n");
}

TEST(NestedArrayReturnSim, APoppedElementBringsItsRows) {
  ExpectPrinted(
      "module t;\n"
      "  int deep [$][$][$] = '{'{'{1, 2}, '{3}}, '{'{4}}, '{'{5, 6}, '{7}}};\n"
      "  int cubes [$][2][2] = '{'{'{1, 2}, '{3, 4}}, '{'{5, 6}, '{7, 8}}};\n"
      "  int one [$] = '{9};\n"
      "  int r [$][$];\n"
      "  int w [$][2];\n"
      "  int m [2][2];\n"
      "  initial begin\n"
      "    r = deep.pop_front(); $display(\"%p %0d\", r, deep.size());\n"
      "    r = {deep.pop_back(), one}; $display(\"%p %0d\", r, deep.size());\n"
      "    r = deep.pop_front(); $display(\"%p %0d\", r, deep.size());\n"
      "    r = deep.pop_front(); $display(\"%p %0d\", r, deep.size());\n"
      "    w = cubes.pop_front(); $display(\"%p %0d\", w, cubes.size());\n"
      "    m = cubes.pop_back(); $display(\"%p %0d\", m, cubes.size());\n"
      "    w = cubes.pop_front(); $display(\"%p %0d\", w, cubes.size());\n"
      "  end\n"
      "endmodule\n",
      "'{'{1, 2}, '{3}} 2\n"
      "'{'{5, 6}, '{7}, '{9}} 1\n"
      "'{'{4}} 0\n"
      "'{} 0\n"
      "'{'{1, 2}, '{3, 4}} 1\n"
      "'{'{5, 6}, '{7, 8}} 0\n"
      "'{'{0, 0}, '{0, 0}} 0\n");
}

TEST(NestedArrayReturnSim, RowsOfStringsAndHandlesComeBack) {
  ExpectPrinted(
      "class C;\n"
      "  int v;\n"
      "  function new(int n);\n"
      "    v = n;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  typedef string names_t [$][$];\n"
      "  typedef C boxes_t [$][$];\n"
      "  function automatic names_t names();\n"
      "    return '{'{\"ab\", \"cde\"}, '{\"f\"}};\n"
      "  endfunction\n"
      "  function automatic boxes_t boxes();\n"
      "    C a = new(5);\n"
      "    C b = new(6);\n"
      "    return '{'{a, b}, '{b}};\n"
      "  endfunction\n"
      "  names_t s;\n"
      "  boxes_t h;\n"
      "  C got;\n"
      "  initial begin\n"
      "    s = names();\n"
      "    $display(\"%0d [%s] [%s]\", s[0].size(), s[0][1], s[1][0]);\n"
      "    h = boxes();\n"
      "    got = h[0][0]; $write(\"%0d \", got.v);\n"
      "    got = h[1][0]; $display(\"%0d\", got.v);\n"
      "  end\n"
      "endmodule\n",
      "2 [cde] [f]\n"
      "5 6\n");
}

TEST(NestedArrayReturnSim, ASliceOfACallGivesTheRowsItNames) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int rows_t [$][$];\n"
      "  int calls;\n"
      "  function automatic rows_t f();\n"
      "    calls++;\n"
      "    return '{'{1}, '{2, 3}, '{4, 5, 6}};\n"
      "  endfunction\n"
      "  int w [$][$];\n"
      "  int d [][$];\n"
      "  initial begin\n"
      "    w = f()[1:2]; $display(\"%p %0d\", w, calls);\n"
      "    d = f()[0:1]; $display(\"%p %0d\", d, calls);\n"
      "  end\n"
      "endmodule\n",
      "'{'{2, 3}, '{4, 5, 6}} 1\n"
      "'{'{1}, '{2, 3}} 2\n");
}

}  // namespace
