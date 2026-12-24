#include <gtest/gtest.h>

#include <format>
#include <initializer_list>
#include <string>
#include <string_view>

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
      "    x = f()[0].pop_back(); show();\n"
      "    x = f().size(); show();\n"
      "    q = f()[0]; show();\n"
      "    q = f()[5]; show();\n"
      "    q = f()[1]; show();\n"
      "    q = f()[u]; show();\n"
      "  end\n"
      "endmodule\n",
      "1 '{} 1\n"
      "3 '{} 1\n"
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
      "  int tables [$][2][2] = '{'{'{1, 2}, '{3, 4}}, '{'{5, 6}, '{7, 8}}};\n"
      "  int one [$] = '{9};\n"
      "  int r [$][$];\n"
      "  int w [$][2];\n"
      "  int m [2][2];\n"
      "  int pair [2] = '{9, 10};\n"
      "  initial begin\n"
      "    r = deep.pop_front(); $display(\"%p %0d\", r, deep.size());\n"
      "    r = {deep.pop_back(), one}; $display(\"%p %0d\", r, deep.size());\n"
      "    r = deep.pop_front(); $display(\"%p %0d\", r, deep.size());\n"
      "    r = deep.pop_front(); $display(\"%p %0d\", r, deep.size());\n"
      "    w = cubes.pop_front(); $display(\"%p %0d\", w, cubes.size());\n"
      "    m = cubes.pop_back(); $display(\"%p %0d\", m, cubes.size());\n"
      "    w = cubes.pop_front(); $display(\"%p %0d\", w, cubes.size());\n"
      "    w = {tables.pop_back(), pair};\n"
      "    $display(\"%p %0d\", w, tables.size());\n"
      "  end\n"
      "endmodule\n",
      "'{'{1, 2}, '{3}} 2\n"
      "'{'{5, 6}, '{7}, '{9}} 1\n"
      "'{'{4}} 0\n"
      "'{} 0\n"
      "'{'{1, 2}, '{3, 4}} 1\n"
      "'{'{5, 6}, '{7, 8}} 0\n"
      "'{'{0, 0}, '{0, 0}} 0\n"
      "'{'{5, 6}, '{7, 8}, '{9, 10}} 1\n");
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

struct CallRead {
  std::string_view read;
  std::string_view shown;
};

void ExpectCallReads(std::initializer_list<CallRead> reads) {
  std::string src =
      "package pk;\n"
      "  typedef logic [11:4] word_t;\n"
      "  function automatic word_t pf(); return 8'hA5; endfunction\n"
      "endpackage\n"
      "class Node;\n"
      "  typedef bit [15:10] value_t;\n"
      "  typedef struct packed { bit [3:0] a; bit [3:0] b; } both_t;\n"
      "  protected Node link;\n"
      "  protected value_t val;\n"
      "  function new(value_t v); val = v; endfunction\n"
      "  function void set_next(Node n); link = n; endfunction\n"
      "  function Node get_next(); return link; endfunction\n"
      "  function value_t get_val(); return val; endfunction\n"
      "  function bit [15:10] spelled(); return val; endfunction\n"
      "  typedef bit [2:1][15:8] pair_t;\n"
      "  function bit [2:1][15:8] pair(); return 16'h5E6F; endfunction\n"
      "  function pair_t named_pair(); return 16'h7A8B; endfunction\n"
      "  function both_t both(); return 8'h9C; endfunction\n"
      "  function bit [3:0] own(); return get_val()[13:10]; endfunction\n"
      "  static function value_t fixed(); return 6'h1D; endfunction\n"
      "  static function bit [3:0] beside(); return fixed()[13:10]; "
      "endfunction\n"
      "endclass\n"
      "module t;\n"
      "  typedef bit [0:7] up_t;\n"
      "  typedef logic [2:1][15:8] rows_t;\n"
      "  typedef logic [3:0] nib_t;\n"
      "  typedef nib_t [3:0] four_t;\n"
      "  typedef struct packed { bit [3:0] a; bit [3:0] b; } ps_t;\n"
      "  int past = 3;\n"
      "  pk::word_t words [$] = '{8'hA5, 8'h3C};\n"
      "  int ints [$] = '{32'h1200, 32'h34};\n"
      "  logic [2:1][15:8] pairs [$] = '{16'hA1B2, 16'h1C2D};\n"
      "  rows_t rows [$] = '{16'hA3B4, 16'h1E2F};\n"
      "  struct { pk::word_t held [2]; } s = '{'{8'h11, 8'h22}};\n"
      "  Node n = new(6'h2C);\n"
      "  function automatic pk::word_t word(); return 8'hA5; endfunction\n"
      "  function automatic up_t up(); return 8'hC5; endfunction\n"
      "  function automatic rows_t two(); return 16'hABCD; endfunction\n"
      "  function automatic four_t four(); return 16'h1234; endfunction\n"
      "  function automatic logic [1:0][7:0] written(); return 16'h5678; "
      "endfunction\n"
      "  function automatic bit [7:4] bits(); return 4'hF; endfunction\n"
      "  function automatic ps_t rec(); return 8'h9C; endfunction\n"
      "  function automatic ps_t [1:0] recs(); return 16'h9C3D; endfunction\n"
      "  function automatic int whole(); return 32'h12345678; endfunction\n"
      "  function automatic Node get_first_node();\n"
      "    Node n1, n2;\n"
      "    n1 = new(6'h00);\n"
      "    n2 = new(6'h2C);\n"
      "    n1.set_next(n2);\n"
      "    return n1;\n"
      "  endfunction\n"
      "  initial begin\n";
  std::string expected;
  for (const CallRead& call : reads) {
    src += std::format("    $display(\"{0} %h\", {0});\n", call.read);
    expected += std::format("{} {}\n", call.read, call.shown);
  }
  ExpectPrinted(src + "  end\nendmodule\n", expected);
}

TEST(SelectOfACallSim, ANamedReturnTypesRangeIsTheOneIndexed) {
  ExpectCallReads({{"word()[11:8]", "a"},
                   {"word()[7:4]", "5"},
                   {"word()[4]", "1"},
                   {"word()[10]", "0"},
                   {"word()[4 +: 4]", "5"},
                   {"word()[11 -: 4]", "a"},
                   {"up()[0:3]", "c"},
                   {"up()[2]", "0"},
                   {"up()[7]", "1"},
                   {"pk::pf()[11:8]", "a"},
                   {"rec()[7:4]", "9"},
                   {"rec()[0]", "0"},
                   {"whole()[15:8]", "56"}});
}

TEST(SelectOfACallSim, AMethodsReturnTypeIsIndexedAsItsClassDeclaresIt) {
  ExpectCallReads({{"n.get_val()[13:10]", "c"},
                   {"n.get_val()[15]", "1"},
                   {"n.spelled()[13:10]", "c"},
                   {"n.both()[7:4]", "9"},
                   {"n.own()", "c"},
                   {"Node::fixed()[13:10]", "d"},
                   {"Node::beside()", "d"},
                   {"get_first_node().get_next().get_val()[13:10]", "c"}});
}

TEST(SelectOfACallSim, AResultOfSeveralDimensionsIsIndexedByElement) {
  ExpectCallReads({{"two()[2]", "ab"},
                   {"two()[1]", "cd"},
                   {"two()[2:1]", "abcd"},
                   {"four()[3]", "1"},
                   {"four()[2]", "2"},
                   {"four()[1:0]", "34"},
                   {"written()[1]", "56"},
                   {"written()[0]", "78"},
                   {"recs()[1]", "9c"},
                   {"recs()[0]", "3d"},
                   {"n.pair()[2]", "5e"},
                   {"n.pair()[1]", "6f"},
                   {"n.pair()[2:1]", "5e6f"},
                   {"n.named_pair()[2]", "7a"}});
}

TEST(SelectOfACallSim, AnIndexOutOfRangeReadsTheTypesDefault) {
  ExpectCallReads({{"bits()[past]", "0"},
                   {"word()[past]", "x"},
                   {"two()[past]", "xx"},
                   {"n.get_val()[past]", "0"}});
}

TEST(SelectOfACallSim, ABuiltInMethodsResultHasTheElementsRange) {
  ExpectCallReads({{"words.sum()[11:8]", "e"},
                   {"s.held.sum()[7:4]", "3"},
                   {"ints.sum()[15:8]", "12"},
                   {"words.size()[1]", "1"},
                   {"words.pop_front()[11:8]", "a"},
                   {"words.pop_back()[7:4]", "c"},
                   {"words.size()", "00000000"}});
}

TEST(SelectOfACallSim, ABuiltInMethodsPackedArrayIsIndexedByElement) {
  ExpectCallReads({{"pairs.sum()[2]", "bd"},
                   {"pairs.sum()[1]", "df"},
                   {"pairs.sum()[2:1]", "bddf"},
                   {"pairs.pop_front()[2]", "a1"},
                   {"pairs.pop_back()[1]", "2d"},
                   {"rows.sum()[2]", "c1"},
                   {"rows.pop_back()[2]", "1e"},
                   {"rows.pop_front()[1]", "b4"}});
}

}  // namespace
