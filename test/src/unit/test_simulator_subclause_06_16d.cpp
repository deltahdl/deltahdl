#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct StringArrayPlace {
  std::string_view where;
  std::string_view outside;
  std::string_view declared;
  std::string_view filled;
  std::string_view later;
  std::string_view earlier;
};

std::string OrderOfElements(const StringArrayPlace& place) {
  SimFixture f;
  std::string out = RunCapture(
      std::format("{0}module t;\n{1}  initial begin\n{2}"
                  "    $display(\"%b%b%b%b\", {3} < {4}, {3} <= {4}, "
                  "{3} > {4}, {3} >= {4});\n"
                  "    $display(\"%b%b%b%b\", {3} < \"abc\", {3} <= \"abc\", "
                  "\"b\" > {4}, \"b\" >= {4});\n"
                  "  end\nendmodule\n",
                  place.outside, place.declared, place.filled, place.later,
                  place.earlier),
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  return out;
}

constexpr StringArrayPlace kQueuePlaces[] = {
    {.where = "assignment pattern initializer",
     .outside = "",
     .declared = "  string q[$] = '{\"b\", \"abc\"};\n",
     .filled = "",
     .later = "q[0]",
     .earlier = "q[1]"},
    {.where = "concatenation initializer",
     .outside = "",
     .declared = "  string q[$] = {\"b\", \"abc\"};\n",
     .filled = "",
     .later = "q[0]",
     .earlier = "q[1]"},
    {.where = "push_back",
     .outside = "",
     .declared = "  string q[$];\n",
     .filled = "    q.push_back(\"b\");\n    q.push_back(\"abc\");\n",
     .later = "q[0]",
     .earlier = "q[1]"},
    {.where = "push_front",
     .outside = "",
     .declared = "  string q[$];\n",
     .filled = "    q.push_front(\"b\");\n    q.push_front(\"abc\");\n",
     .later = "q[1]",
     .earlier = "q[0]"},
    {.where = "insert",
     .outside = "",
     .declared = "  string q[$];\n",
     .filled = "    q.insert(0, \"b\");\n    q.insert(1, \"abc\");\n",
     .later = "q[0]",
     .earlier = "q[1]"},
    {.where = "write past the last element",
     .outside = "",
     .declared = "  string q[$];\n",
     .filled = "    q[0] = \"b\";\n    q[1] = \"abc\";\n",
     .later = "q[0]",
     .earlier = "q[1]"},
    {.where = "write over an element",
     .outside = "",
     .declared = "  string q[$] = '{\"x\", \"y\"};\n",
     .filled = "    q[0] = \"b\";\n    q[1] = \"abc\";\n",
     .later = "q[0]",
     .earlier = "q[$]"},
    {.where = "element type named by a typedef",
     .outside = "",
     .declared = "  typedef string name_t;\n  name_t q[$];\n",
     .filled = "    q.push_back(\"b\");\n    q.push_back(\"abc\");\n",
     .later = "q[0]",
     .earlier = "q[1]"},
    {.where = "queue of queues",
     .outside = "",
     .declared = "  string q[$][$] = '{'{\"b\", \"abc\"}};\n",
     .filled = "",
     .later = "q[0][0]",
     .earlier = "q[0][1]"},
    {.where = "queue held by a fixed-size array",
     .outside = "",
     .declared = "  string q[2][$];\n",
     .filled = "    q[1].push_back(\"b\");\n    q[1].push_back(\"abc\");\n",
     .later = "q[1][0]",
     .earlier = "q[1][1]"},
    {.where = "queue member of a structure",
     .outside = "",
     .declared = "  struct { string q[$]; } s;\n",
     .filled = "    s.q.push_back(\"b\");\n    s.q.push_back(\"abc\");\n",
     .later = "s.q[0]",
     .earlier = "s.q[1]"},
};

TEST(StringArrayElements, AQueuesElementsCompareInLexicographicOrder) {
  for (const StringArrayPlace& place : kQueuePlaces) {
    SCOPED_TRACE(place.where);
    EXPECT_EQ(OrderOfElements(place), "0011\n0011\n");
  }
}

constexpr StringArrayPlace kDynamicArrayPlaces[] = {
    {.where = "initializer",
     .outside = "",
     .declared = "  string d[] = '{\"b\", \"abc\"};\n",
     .filled = "",
     .later = "d[0]",
     .earlier = "d[1]"},
    {.where = "assignment of a pattern",
     .outside = "",
     .declared = "  string d[];\n",
     .filled = "    d = '{\"b\", \"abc\"};\n",
     .later = "d[0]",
     .earlier = "d[1]"},
    {.where = "indexed write",
     .outside = "",
     .declared = "  string d[];\n",
     .filled = "    d = new[2];\n    d[0] = \"b\";\n    d[1] = \"abc\";\n",
     .later = "d[0]",
     .earlier = "d[1]"},
};

TEST(StringArrayElements, ADynamicArraysElementsCompareInLexicographicOrder) {
  for (const StringArrayPlace& place : kDynamicArrayPlaces) {
    SCOPED_TRACE(place.where);
    EXPECT_EQ(OrderOfElements(place), "0011\n0011\n");
  }
}

constexpr StringArrayPlace kAssociativeArrayPlaces[] = {
    {.where = "initializer with string keys",
     .outside = "",
     .declared = "  string a[string] = '{\"k\": \"b\", \"m\": \"abc\"};\n",
     .filled = "",
     .later = "a[\"k\"]",
     .earlier = "a[\"m\"]"},
    {.where = "indexed write with string keys",
     .outside = "",
     .declared = "  string a[string];\n",
     .filled = "    a[\"k\"] = \"b\";\n    a[\"m\"] = \"abc\";\n",
     .later = "a[\"k\"]",
     .earlier = "a[\"m\"]"},
    {.where = "initializer with integral keys",
     .outside = "",
     .declared = "  string a[int] = '{1: \"b\", 2: \"abc\"};\n",
     .filled = "",
     .later = "a[1]",
     .earlier = "a[2]"},
    {.where = "indexed write with integral keys",
     .outside = "",
     .declared = "  string a[int];\n",
     .filled = "    a[1] = \"b\";\n    a[2] = \"abc\";\n",
     .later = "a[1]",
     .earlier = "a[2]"},
    {.where = "default value",
     .outside = "",
     .declared = "  string a[int] = '{2: \"abc\", default: \"b\"};\n",
     .filled = "",
     .later = "a[7]",
     .earlier = "a[2]"},
};

TEST(StringArrayElements,
     AnAssociativeArraysElementsCompareInLexicographicOrder) {
  for (const StringArrayPlace& place : kAssociativeArrayPlaces) {
    SCOPED_TRACE(place.where);
    EXPECT_EQ(OrderOfElements(place), "0011\n0011\n");
  }
}

constexpr std::string_view kClassOfArrays =
    "class C;\n  string q[$];\n  string d[];\n  string a[int];\n"
    "  string f[2];\n  string fq[2][$];\n  static string s[$];\n"
    "endclass\n";

constexpr StringArrayPlace kPropertyPlaces[] = {
    {.where = "queue",
     .outside = kClassOfArrays,
     .declared = "  C c = new;\n",
     .filled = "    c.q.push_back(\"b\");\n    c.q.push_back(\"abc\");\n",
     .later = "c.q[0]",
     .earlier = "c.q[1]"},
    {.where = "dynamic array",
     .outside = kClassOfArrays,
     .declared = "  C c = new;\n",
     .filled = "    c.d = new[2];\n    c.d[0] = \"b\";\n"
               "    c.d[1] = \"abc\";\n",
     .later = "c.d[0]",
     .earlier = "c.d[1]"},
    {.where = "associative array",
     .outside = kClassOfArrays,
     .declared = "  C c = new;\n",
     .filled = "    c.a[1] = \"b\";\n    c.a[2] = \"abc\";\n",
     .later = "c.a[1]",
     .earlier = "c.a[2]"},
    {.where = "fixed-size array",
     .outside = kClassOfArrays,
     .declared = "  C c = new;\n",
     .filled = "    c.f[0] = \"b\";\n    c.f[1] = \"abc\";\n",
     .later = "c.f[0]",
     .earlier = "c.f[1]"},
    {.where = "queue held by a fixed-size array",
     .outside = kClassOfArrays,
     .declared = "  C c = new;\n",
     .filled = "    c.fq[1].push_back(\"b\");\n"
               "    c.fq[1].push_back(\"abc\");\n",
     .later = "c.fq[1][0]",
     .earlier = "c.fq[1][1]"},
    {.where = "static queue",
     .outside = kClassOfArrays,
     .declared = "",
     .filled = "    C::s.push_back(\"b\");\n    C::s.push_back(\"abc\");\n",
     .later = "C::s[0]",
     .earlier = "C::s[1]"},
};

TEST(StringArrayElements, APropertysElementsCompareInLexicographicOrder) {
  for (const StringArrayPlace& place : kPropertyPlaces) {
    SCOPED_TRACE(place.where);
    EXPECT_EQ(OrderOfElements(place), "0011\n0011\n");
  }
}

constexpr std::string_view kPackageOfArrays =
    "package p;\n  string q[$] = '{\"b\", \"abc\"};\n"
    "  string d[] = '{\"b\", \"abc\"};\n"
    "  string a[int] = '{1: \"b\", 2: \"abc\"};\nendpackage\n";

constexpr StringArrayPlace kPackagePlaces[] = {
    {.where = "queue",
     .outside = kPackageOfArrays,
     .declared = "",
     .filled = "",
     .later = "p::q[0]",
     .earlier = "p::q[1]"},
    {.where = "dynamic array",
     .outside = kPackageOfArrays,
     .declared = "",
     .filled = "",
     .later = "p::d[0]",
     .earlier = "p::d[1]"},
    {.where = "associative array",
     .outside = kPackageOfArrays,
     .declared = "",
     .filled = "",
     .later = "p::a[1]",
     .earlier = "p::a[2]"},
};

TEST(StringArrayElements, APackagesElementsCompareInLexicographicOrder) {
  for (const StringArrayPlace& place : kPackagePlaces) {
    SCOPED_TRACE(place.where);
    EXPECT_EQ(OrderOfElements(place), "0011\n0011\n");
  }
}

TEST(StringArrayElements, ALocalsAndAFormalsElementsCompareAsStrings) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string mq[$] = '{\"b\", \"abc\"};\n"
                       "  string md[] = '{\"b\", \"abc\"};\n"
                       "  string ma[int] = '{1: \"b\", 2: \"abc\"};\n"
                       "  function automatic void locals();\n"
                       "    string q[$];\n"
                       "    string d[];\n"
                       "    string a[int];\n"
                       "    q.push_back(\"b\");\n"
                       "    q.push_back(\"abc\");\n"
                       "    d = new[2];\n"
                       "    d[0] = \"b\";\n"
                       "    d[1] = \"abc\";\n"
                       "    a[1] = \"b\";\n"
                       "    a[2] = \"abc\";\n"
                       "    $display(\"%b%b%b %b%b%b\", q[0] < q[1], "
                       "d[0] < d[1], a[1] < a[2], q[0] >= q[1], "
                       "d[0] >= d[1], a[1] >= a[2]);\n"
                       "  endfunction\n"
                       "  function automatic void formals(string q[$], "
                       "string d[], string a[int]);\n"
                       "    $display(\"%b%b%b %b%b%b\", q[0] < q[1], "
                       "d[0] < d[1], a[1] < a[2], q[0] >= q[1], "
                       "d[0] >= d[1], a[1] >= a[2]);\n"
                       "    q[0] = \"c\";\n"
                       "    d[0] = \"c\";\n"
                       "    a[1] = \"c\";\n"
                       "    $display(\"%b%b%b\", q[0] > \"bcd\", "
                       "d[0] > \"bcd\", a[1] > \"bcd\");\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    locals();\n"
                       "    formals(mq, md, ma);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "000 111\n000 111\n111\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringArrayElements, AWithClausesItemComparesAsAString) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string q[$] = '{\"b\", \"abc\", \"c\"};\n"
                       "  string d[] = '{\"b\", \"abc\", \"c\"};\n"
                       "  string a[int] = '{1: \"b\", 2: \"abc\", 3: \"c\"};\n"
                       "  int found[$];\n"
                       "  int n;\n"
                       "  initial begin\n"
                       "    found = q.find_index with (item < \"b\");\n"
                       "    $display(\"%0d %0d\", found.size(), found[0]);\n"
                       "    found = d.find_index(s) with (s < \"b\");\n"
                       "    $display(\"%0d %0d\", found.size(), found[0]);\n"
                       "    found = a.find_index with (item < \"b\");\n"
                       "    $display(\"%0d %0d\", found.size(), found[0]);\n"
                       "    n = q.sum with (int'(item > \"abc\"));\n"
                       "    $display(\"%0d\", n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1\n1 1\n1 2\n2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringArrayElements, AnAmbiguousConditionOverElementsGivesAString) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  logic x = 1'bx;\n"
                "  string q[$] = '{\"ab\", \"cd\", \"ab\"};\n"
                "  string d[] = '{\"ab\", \"cd\", \"ab\"};\n"
                "  string a[int] = '{0: \"ab\", 1: \"cd\", 2: \"ab\"};\n"
                "  string r[6];\n"
                "  initial begin\n"
                "    r[0] = x ? q[0] : q[1];\n"
                "    r[1] = x ? q[0] : q[2];\n"
                "    r[2] = x ? d[0] : d[1];\n"
                "    r[3] = x ? d[0] : d[2];\n"
                "    r[4] = x ? a[0] : a[1];\n"
                "    r[5] = x ? a[0] : a[2];\n"
                "    foreach (r[i]) $display(\"[%s] %0d\", r[i], r[i].len());\n"
                "  end\n"
                "endmodule\n",
                f),
            "[] 0\n[ab] 2\n[] 0\n[ab] 2\n[] 0\n[ab] 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringArrayElements, APackagesArraysKeepAndSortWholeStrings) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  string q[$] = '{\"pear tree\", \"fig\"};\n"
                       "  string d[] = '{\"pear tree\", \"fig\", "
                       "\"apple pie\"};\n"
                       "endpackage\n"
                       "module t;\n"
                       "  initial begin\n"
                       "    p::q.push_back(\"apple pie\");\n"
                       "    $display(\"%s|%s|%s\", p::q[0], p::q[1], "
                       "p::q[2]);\n"
                       "    p::q.sort();\n"
                       "    p::d.sort();\n"
                       "    $display(\"%s|%s|%s\", p::q[0], p::q[1], "
                       "p::q[2]);\n"
                       "    $display(\"%s|%s|%s\", p::d[0], p::d[1], "
                       "p::d[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "pear tree|fig|apple pie\n"
            "apple pie|fig|pear tree\n"
            "apple pie|fig|pear tree\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringArrayElements, ACharacterOfAnElementIsReadAndWritten) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  string a[int];\n"
                 "endclass\n"
                 "module t;\n"
                 "  C c = new;\n"
                 "  string q[$] = '{\"abc\"};\n"
                 "  string d[] = '{\"abc\"};\n"
                 "  string a[int] = '{3: \"abc\"};\n"
                 "  string s[string] = '{\"k\": \"abc\"};\n"
                 "  logic [1:0] at = 2'bxx;\n"
                 "  initial begin\n"
                 "    $display(\"%0d %0d %0d %0d %0d\", q[0][0], d[0][2], "
                 "a[3][1], s[\"k\"][0], q[0][9]);\n"
                 "    q[0][1] = \"X\";\n"
                 "    d[0][1] = \"X\";\n"
                 "    a[3][1] = \"X\";\n"
                 "    s[\"k\"][1] = \"X\";\n"
                 "    $display(\"%s %s %s %s\", q[0], d[0], a[3], s[\"k\"]);\n"
                 "    q[0][0] = \"\\0\";\n"
                 "    d[0][7] = \"Z\";\n"
                 "    a[3][at] = \"Z\";\n"
                 "    s[\"k\"][0] = \"\\0\";\n"
                 "    $display(\"%s %s %s %s\", q[0], d[0], a[3], s[\"k\"]);\n"
                 "    c.a[1] = \"abc\";\n"
                 "    c.a[1][1] = \"X\";\n"
                 "    $display(\"%s %0d\", c.a[1], c.a[1][2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "97 99 98 97 0\naXc aXc aXc aXc\naXc aXc aXc aXc\naXc 99\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringArrayElements, AStoredLiteralLosesItsZeroCharacters) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  string s;\n"
                       "  string f[1];\n"
                       "endclass\n"
                       "module t;\n"
                       "  string q[$];\n"
                       "  string d[] = '{\"a\\0b\"};\n"
                       "  string a[int];\n"
                       "  C c = new;\n"
                       "  initial begin\n"
                       "    q.push_back(\"a\\0b\");\n"
                       "    a[1] = \"a\\0b\";\n"
                       "    c.s = \"a\\0b\";\n"
                       "    c.f[0] = \"a\\0b\";\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", q[0].len(), "
                       "d[0].len(), a[1].len(), c.s.len(), c.f[0].len());\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", q[0][1], "
                       "d[0][1], a[1][1], c.s[1], c.f[0][1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 2 2 2 2\n98 98 98 98 98\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringArrayElements, ACharacterOfAnElementOfManyDimensionsIsRead) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk;\n"
                 "  string pm [2][2];\n"
                 "endpackage\n"
                 "module u;\n"
                 "  string um [2][2];\n"
                 "endmodule\n"
                 "module t;\n"
                 "  string m [2][2];\n"
                 "  string c [2][1][2];\n"
                 "  string s [2];\n"
                 "  logic [7:0] b [2][2];\n"
                 "  int i = 1;\n"
                 "  u u1();\n"
                 "  initial begin\n"
                 "    string l [2][2];\n"
                 "    m[1][0] = \"ab\"; m[1][1] = \"cd\";\n"
                 "    c[1][0][1] = \"ef\"; l[0][1] = \"gh\";\n"
                 "    pk::pm[1][0] = \"ij\"; u1.um[0][1] = \"kl\";\n"
                 "    s[1] = \"mn\"; b[1][1] = 8'h04;\n"
                 "    $display(\"%0d %0d %0d %0d\", m[1][0][0], m[i][i][i],\n"
                 "             c[1][0][1][0], l[0][1][1]);\n"
                 "    $display(\"%0d %0d %0d\", pk::pm[1][0][1],\n"
                 "             u1.um[0][1][0], m[1][0][2]);\n"
                 "    $display(\"%0d %b %b\", s[1][0], b[1][1][2],\n"
                 "             b[1][1][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "97 100 101 104\n106 107 0\n109 1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringInAnInstance, EachMethodThatAnswersAValueReadsIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module sub; string ms; endmodule\n"
          "module t;\n"
          "  sub u();\n"
          "  initial begin\n"
          "    u.ms = \"aBc\";\n"
          "    $display(\"%s %s %s\", u.ms.toupper(), u.ms.tolower(),\n"
          "             u.ms.substr(1, 2));\n"
          "    $display(\"%0d %0d %0d\", u.ms.compare(\"aBc\") == 0,\n"
          "             u.ms.compare(\"b\") < 0,\n"
          "             u.ms.icompare(\"AbC\") == 0);\n"
          "    u.ms = \"11\";\n"
          "    $display(\"%0d %0d %0d %0d\", u.ms.atoi(), u.ms.atohex(),\n"
          "             u.ms.atooct(), u.ms.atobin());\n"
          "    u.ms = \"2.5\";\n"
          "    $display(\"%0.2f %s\", u.ms.atoreal(), u.ms);\n"
          "  end\n"
          "endmodule\n",
          f),
      "ABC abc Bc\n1 1 1\n11 17 9 3\n2.50 2.5\n");
}

TEST(StringInAnInstance, EachMethodThatStoresANumberWritesIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module sub; string ms; endmodule\n"
                 "module t;\n"
                 "  sub u();\n"
                 "  initial begin\n"
                 "    u.ms.itoa(-7); $display(\"%s\", u.ms);\n"
                 "    u.ms.hextoa(255); $display(\"%s\", u.ms.tolower());\n"
                 "    u.ms.octtoa(8); $display(\"%s\", u.ms);\n"
                 "    u.ms.bintoa(5); $display(\"%s\", u.ms);\n"
                 "    u.ms.realtoa(1.5);\n"
                 "    $display(\"%0.2f\", u.ms.atoreal());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "-7\nff\n10\n101\n1.50\n");
}

constexpr std::string_view kClassesWithStrings =
    "package pk;\n"
    "  class C; static string s = \"abc\"; endclass\n"
    "  class D extends C; endclass\n"
    "  class O;\n"
    "    class C; static string s = \"inner\"; endclass\n"
    "  endclass\n"
    "  class W; function int len(); return 42; endfunction endclass\n"
    "  class H; static W w = new; endclass\n"
    "endpackage\n"
    "class U; static string s = \"unit\"; endclass\n"
    "class Outer;\n"
    "  class C; static string s = \"nested7\"; endclass\n"
    "endclass\n"
    "class P #(parameter string text = \"none\");\n"
    "  static string s = text;\n"
    "endclass\n"
    "typedef P#(\"typed in\") typed_t;\n";

std::string OutputWithClasses(std::string_view statements) {
  SimFixture f;
  std::string out =
      RunCapture(std::format("{}module t;\n  initial begin\n{}  end\n"
                             "endmodule\n",
                             kClassesWithStrings, statements),
                 f);
  EXPECT_FALSE(f.diag.HasErrors()) << statements;
  return out;
}

std::string LengthAndUpperCaseOf(std::string_view name) {
  return OutputWithClasses(
      std::format("    $display(\"%0d %s\", {0}.len(), {0}.toupper());\n"
                  "    $display(\"%0d %s\", {0}.len, {0}.toupper);\n",
                  name));
}

TEST(StringNamedByScope, AMethodReadsItWhateverScopesNameItsClass) {
  EXPECT_EQ(LengthAndUpperCaseOf("pk::C::s"), "3 ABC\n3 ABC\n");
  EXPECT_EQ(LengthAndUpperCaseOf("pk::D::s"), "3 ABC\n3 ABC\n");
  EXPECT_EQ(LengthAndUpperCaseOf("pk::O::C::s"), "5 INNER\n5 INNER\n");
  EXPECT_EQ(LengthAndUpperCaseOf("Outer::C::s"), "7 NESTED7\n7 NESTED7\n");
  EXPECT_EQ(LengthAndUpperCaseOf("U::s"), "4 UNIT\n4 UNIT\n");
  EXPECT_EQ(LengthAndUpperCaseOf("P#(\"given\")::s"), "5 GIVEN\n5 GIVEN\n");
  EXPECT_EQ(LengthAndUpperCaseOf("typed_t::s"), "8 TYPED IN\n8 TYPED IN\n");
}

TEST(StringNamedByScope, PutcWritesItWhateverScopesNameItsClass) {
  EXPECT_EQ(
      OutputWithClasses("    pk::C::s.putc(0, \"z\");\n"
                        "    pk::O::C::s.putc(1, \"y\");\n"
                        "    Outer::C::s.putc(6, \"x\");\n"
                        "    $display(\"%s %s %s\", pk::C::s, pk::O::C::s,\n"
                        "             Outer::C::s);\n"),
      "zbc iyner nestedx\n");
}

TEST(StringNamedByScope, AHandleNamedByScopeRunsItsClasssOwnLen) {
  EXPECT_EQ(OutputWithClasses("    $display(\"%0d\", pk::H::w.len());\n"),
            "42\n");
}

}  // namespace
