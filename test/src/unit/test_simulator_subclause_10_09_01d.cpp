#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kSources =
    "package pk;\n"
    "  int row [3] = '{1, 2, 3};\n"
    "  localparam int prow [3] = '{1, 2, 3};\n"
    "  int q1 [$] = '{21};\n"
    "  localparam int pq1 [$] = '{21};\n"
    "  int qv [$] = '{1, 2};\n"
    "  localparam int pqv [$] = '{1, 2};\n"
    "endpackage\n"
    "int row [3] = '{4, 5, 6};\n"
    "localparam int prow [3] = '{4, 5, 6};\n"
    "int q1 [$] = '{22};\n"
    "localparam int pq1 [$] = '{22};\n"
    "int qv [$] = '{1, 2, 3};\n"
    "localparam int pqv [$] = '{1, 2, 3};\n"
    "module sub;\n"
    "  int row [3] = '{7, 8, 9};\n"
    "  localparam int prow [3] = '{7, 8, 9};\n"
    "  int q1 [$] = '{23};\n"
    "  localparam int pq1 [$] = '{23};\n"
    "  int qv [$] = '{1, 2, 3, 4};\n"
    "  localparam int pqv [$] = '{1, 2, 3, 4};\n"
    "endmodule\n"
    "class C;\n"
    "  int row [3] = '{10, 11, 12};\n"
    "  int q1 [$] = '{24};\n"
    "  int qv [$] = '{1, 2, 3, 4, 5};\n"
    "  static int srow [3] = '{16, 17, 18};\n"
    "endclass\n"
    "class D extends C;\n"
    "  int pad;\n"
    "endclass\n"
    "module top;\n"
    "  typedef int row_t [3];\n"
    "  sub u ();\n"
    "  C c;\n"
    "  D dh;\n"
    "  int row [3] = '{13, 14, 15};\n"
    "  localparam int prow [3] = '{13, 14, 15};\n"
    "  int q1 [$] = '{25};\n"
    "  localparam int pq1 [$] = '{25};\n"
    "  int qv [$] = '{1, 2, 3, 4, 5, 6};\n"
    "  localparam int pqv [$] = '{1, 2, 3, 4, 5, 6};\n";

struct NamedArray {
  std::string_view name;
  std::string_view printed;
};

struct Namings {
  std::vector<NamedArray> variables;
  std::vector<NamedArray> parameters;
};

struct Item {
  std::string_view declared;
  std::string_view pattern;
  std::string_view name;
  std::vector<std::string_view> reads;
  std::string_view printed;
};

using ItemList = std::vector<Item>;

std::string Fill(std::string_view text, std::string_view with) {
  std::string out;
  for (char ch : text) {
    if (ch == '#') {
      out += with;
    } else {
      out += ch;
    }
  }
  return out;
}

std::string Display(const Item& item) {
  std::string format;
  std::string args;
  for (std::string_view read : item.reads) {
    format += format.empty() ? "%0d" : " %0d";
    args += std::format(", {}{}", item.name, read);
  }
  return std::format("$display(\"{}\"{});\n", format, args);
}

std::string Declarations(const ItemList& items, std::string_view indent,
                         std::string_view qualifier, std::string_view source) {
  std::string out;
  for (const Item& item : items) {
    out += std::format("{}{}{}", indent, qualifier, item.declared);
    if (!source.empty())
      out += std::format(" = {}", Fill(item.pattern, source));
    out += ";\n";
  }
  return out;
}

std::string Assignments(const ItemList& items, std::string_view indent,
                        std::string_view source) {
  std::string out;
  for (const Item& item : items) {
    out += std::format("{}{} = {};\n", indent, item.name,
                       Fill(item.pattern, source));
  }
  return out;
}

std::string Displays(const ItemList& items, std::string_view indent) {
  std::string out;
  for (const Item& item : items)
    out += std::format("{}{}", indent, Display(item));
  return out;
}

std::string InFunction(const std::string& body) {
  return "  function automatic void f();\n" + body +
         "  endfunction\n  initial begin\n    c = new;\n    dh = new;\n    "
         "f();\n  end\n";
}

std::vector<std::string> ProcedureDesigns(const ItemList& items,
                                          std::string_view source) {
  const std::string kHead(kSources);
  const std::string kBlock =
      "  initial begin\n    c = new;\n    dh = new;\n    begin\n" +
      Declarations(items, "      ", "automatic ", source) +
      Displays(items, "      ") + "    end\n  end\n";
  const std::string kAssigned =
      Declarations(items, "  ", "", "") +
      "  initial begin\n    c = new;\n    dh = new;\n" +
      Assignments(items, "    ", source) + Displays(items, "    ") + "  end\n";
  const std::string kFunction =
      Declarations(items, "    ", "automatic ", source) +
      Displays(items, "    ");
  const std::string kFunctionAssigned =
      Declarations(items, "    ", "automatic ", "") +
      Assignments(items, "    ", source) + Displays(items, "    ");
  return {kHead + kBlock + "endmodule\n", kHead + kAssigned + "endmodule\n",
          kHead + InFunction(kFunction) + "endmodule\n",
          kHead + InFunction(kFunctionAssigned) + "endmodule\n"};
}

std::string StaticDesign(const ItemList& items, std::string_view source) {
  return std::string(kSources) + Declarations(items, "  ", "", source) +
         "  initial begin\n" + Displays(items, "    ") + "  end\nendmodule\n";
}

std::string Expected(const ItemList& items, std::string_view printed) {
  std::string out;
  for (const Item& item : items)
    out += std::format("{}\n", Fill(item.printed, printed));
  return out;
}

void ExpectRunPrints(const std::string& src, const std::string& expected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), expected) << src;
  EXPECT_FALSE(f.has_errors) << src;
}

Namings RowNamings() {
  return {{{"pk::row", "1 2 3"},
           {"$unit::row", "4 5 6"},
           {"u.row", "7 8 9"},
           {"c.row", "10 11 12"},
           {"C::srow", "16 17 18"},
           {"dh.row", "10 11 12"},
           {"row", "13 14 15"}},
          {{"pk::prow", "1 2 3"},
           {"$unit::prow", "4 5 6"},
           {"u.prow", "7 8 9"},
           {"prow", "13 14 15"}}};
}

void ExpectEachNamingFills(const ItemList& items,
                           const Namings& namings = RowNamings()) {
  for (const NamedArray& array : namings.variables) {
    for (const std::string& src : ProcedureDesigns(items, array.name))
      ExpectRunPrints(src, Expected(items, array.printed));
  }
  for (const NamedArray& array : namings.parameters)
    ExpectRunPrints(StaticDesign(items, array.name),
                    Expected(items, array.printed));
}

uint32_t LineOfItem(const std::string& src, const Item& item,
                    std::string_view name) {
  const std::string kFilled = Fill(item.pattern, name);
  size_t pos = src.find(std::format("{} = {}", item.declared, kFilled));
  if (pos == std::string::npos)
    pos = src.find(std::format(" {} = {}", item.name, kFilled));
  return static_cast<uint32_t>(
             std::ranges::count(std::string_view(src).substr(0, pos), '\n')) +
         1;
}

void ExpectEachItemReported(const std::string& src, const ItemList& items,
                            const NamedArray& queue) {
  SimFixture f;
  RunCapture(src, f);
  const std::string kMessage = std::format(
      "the {}-bit value for a type or default key cannot be cast to its "
      "32-bit element",
      queue.printed);
  for (const Item& item : items) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage,
                              LineOfItem(src, item, queue.name), "6.24.3"))
        << item.name << "\n"
        << src;
  }
}

std::vector<std::string_view> SixLeaves() {
  return {"[0][0]", "[0][1]", "[0][2]", "[1][0]", "[1][1]", "[1][2]"};
}

TEST(NamedArrayItem, AnArrayNamedThroughAScopeOrHandleFillsItsPatternItem) {
  const ItemList kItems = {
      {"int g [int][3]",
       "'{1: #, default: #}",
       "g",
       {"[1][0]", "[1][1]", "[1][2]", "[5][0]", "[5][1]", "[5][2]"},
       "# #"},
      {"int q [$][3]", "'{#, #}", "q", SixLeaves(), "# #"},
      {"int d [][3]", "'{#, #}", "d", SixLeaves(), "# #"},
      {"int k [int][2][3]",
       "'{4: '{0: #, default: #}}",
       "k",
       {"[4][0][0]", "[4][0][1]", "[4][0][2]", "[4][1][0]", "[4][1][1]",
        "[4][1][2]"},
       "# #"},
      {"int m [2][3]", "'{#, #}", "m", SixLeaves(), "# #"},
      {"int dm [2][3]", "'{default: #}", "dm", SixLeaves(), "# #"},
      {"int tm [2][3]", "'{row_t: #}", "tm", SixLeaves(), "# #"},
  };
  ExpectEachNamingFills(kItems);
}

TEST(NamedArrayItem, AnArrayNamedThroughAScopeOrHandleIsItsElementsInAConcat) {
  const std::vector<std::string_view> kFour = {"[0]", "[1]", "[2]", "[3]"};
  const ItemList kItems = {
      {"int fa [4]", "{#, 4}", "fa", kFour, "# 4"},
      {"int da []", "{#, 4}", "da", kFour, "# 4"},
      {"int qa [$]", "{#, 4}", "qa", kFour, "# 4"},
  };
  ExpectEachNamingFills(kItems);
}

ItemList QueueKeyItems() {
  const std::vector<std::string_view> kThree = {"[0]", "[1]", "[2]"};
  const std::vector<std::string_view> kRow = {"[0][0]", "[0][1]"};
  return {
      {"int ca [3]", "'{default: #}", "ca", kThree, "# # #"},
      {"int ka [3]", "'{int: #}", "ka", kThree, "# # #"},
      {"int ba [2][3]", "'{default: #}", "ba", SixLeaves(), "# # # # # #"},
      {"int fi [int][2]",
       "'{1: '{default: #}}",
       "fi",
       {"[1][0]", "[1][1]"},
       "# #"},
      {"int fq [$][2]", "'{'{default: #}}", "fq", kRow, "# #"},
      {"int fd [][2]", "'{'{default: #}}", "fd", kRow, "# #"},
  };
}

TEST(NamedQueueKeyValue, AOneIntQueueNamedThroughAScopeOrHandleFillsEachInt) {
  ExpectEachNamingFills(QueueKeyItems(), {{{"pk::q1", "21"},
                                           {"$unit::q1", "22"},
                                           {"u.q1", "23"},
                                           {"c.q1", "24"},
                                           {"q1", "25"}},
                                          {{"pk::pq1", "21"},
                                           {"$unit::pq1", "22"},
                                           {"u.pq1", "23"},
                                           {"pq1", "25"}}});
}

TEST(NamedQueueKeyValue,
     AQueueOfAnotherSizeNamedThroughAScopeOrHandleIsReported) {
  const ItemList kItems = QueueKeyItems();
  const std::vector<NamedArray> kVariables = {{"pk::qv", "64"},
                                              {"$unit::qv", "96"},
                                              {"u.qv", "128"},
                                              {"c.qv", "160"},
                                              {"qv", "192"}};
  for (const NamedArray& queue : kVariables) {
    for (const std::string& src : ProcedureDesigns(kItems, queue.name))
      ExpectEachItemReported(src, kItems, queue);
  }
  const std::vector<NamedArray> kParameters = {{"pk::pqv", "64"},
                                               {"$unit::pqv", "96"},
                                               {"u.pqv", "128"},
                                               {"pqv", "192"}};
  for (const NamedArray& queue : kParameters)
    ExpectEachItemReported(StaticDesign(kItems, queue.name), kItems, queue);
}

TEST(ArrayOfQueuesPattern, EachItemFillsTheQueueOrDynamicArrayItMatches) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int a [2][$] = '{'{1, 2}, '{3}};\n"
          "  int d [2][] = '{'{1, 2}, '{3}};\n"
          "  int r [2][$] = '{2{'{4, 5}}};\n"
          "  int x [2][3][$] = '{'{'{1}, {}, '{2, 3}}, '{'{4}, '{5, 6, 7}, "
          "{}}};\n"
          "  int b [2][$];\n"
          "  int e [2][];\n"
          "  int y [2][3][$];\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", a[0][1], a[1][0],\n"
          "             a[0].size(), a[1].size(), d[0][1], d[1][0], "
          "d[0].size());\n"
          "    $display(\"%0d %0d %0d\", r[1][1], r[0][0], r[0].size());\n"
          "    $display(\"%0d %0d %0d %0d %0d\", x[0][2][1], x[1][1][2],\n"
          "             x[0][1].size(), x[1][1].size(), x[0][0][0]);\n"
          "    b[0].push_back(9);\n"
          "    b = '{1: '{7}, 0: {}};\n"
          "    e = '{'{1}, '{2, 3, 4}};\n"
          "    y = '{'{{}, '{1}, {}}, '{0: {}, 1: {}, 2: '{8, 9}}};\n"
          "    $display(\"%0d %0d %0d %0d %0d\", b[1][0], b[0].size(), "
          "e[1][2],\n"
          "             e[1].size(), e[0][0]);\n"
          "    $display(\"%0d %0d %0d %0d\", y[1][2][1], y[0][1][0],\n"
          "             y[0][0].size(), y[1][2].size());\n"
          "    y[0] = '{'{3}, {}, '{4, 5}};\n"
          "    $display(\"%0d %0d %0d %0d\", y[0][0][0], y[0][1].size(),\n"
          "             y[0][2][1], y[1][2][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 3 2 1 2 3 2\n5 4 2\n3 7 0 3 1\n7 0 4 3 1\n9 1 0 2\n3 0 5 8\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayOfQueuesPattern, EachItemReplacesTheQueueOfQueuesItMatches) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int w [2][$][$];\n"
                 "  initial begin\n"
                 "    w[1].push_back('{9});\n"
                 "    w = '{'{'{1, 2}, '{3}}, '{'{4}}};\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", w[0].size(),\n"
                 "             w[0][0].size(), w[0][0][1], w[0][1][0],\n"
                 "             w[1].size(), w[1][0][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 2 2 3 1 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(SelfReadingPattern, EveryItemReadsTheTargetBeforeAnyElementIsWritten) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct { int x; int y; } st_t;\n"
          "module t;\n"
          "  int z [2] = '{1, 2};\n"
          "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "  int n [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "  int k [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "  int d [3:0] = '{1, 2, 3, 4};\n"
          "  st_t s [2] = '{'{1, 2}, '{3, 4}};\n"
          "  int qa [2][$] = '{'{1}, '{2, 3}};\n"
          "  int b [4] = '{1, 2, 3, 4};\n"
          "  int m2 [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "  int w [2] = '{1, 2};\n"
          "  function automatic int lf();\n"
          "    int l [2] = '{1, 2};\n"
          "    l = '{l[1], l[0]};\n"
          "    return l[0] * 10 + l[1];\n"
          "  endfunction\n"
          "  initial begin\n"
          "    z = '{z[1], z[0]};\n"
          "    m = '{m[1], m[0]};\n"
          "    n = '{'{n[1][1], n[0][0]}, '{n[0][1], n[1][0]}};\n"
          "    k = '{1: k[0], 0: k[1]};\n"
          "    d = '{d[0], d[1], d[2], d[3]};\n"
          "    s = '{s[1], s[0]};\n"
          "    qa = '{qa[1], qa[0]};\n"
          "    b[0:1] = '{b[1], b[0]};\n"
          "    m2[1] = '{m2[1][1], m2[1][0]};\n"
          "    w <= '{w[1], w[0]};\n"
          "    #1;\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", z[0], z[1], m[0][0], "
          "m[0][1], m[1][0], m[1][1]);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", n[0][0], n[0][1], "
          "n[1][0], n[1][1], k[0][0], k[0][1], k[1][0], k[1][1]);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", d[3], d[2], d[1], "
          "d[0], s[0].x, s[0].y, s[1].x, s[1].y);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", "
          "qa[0].size(), qa[1].size(), qa[1][0], b[0], b[1], m2[1][0], "
          "m2[1][1], w[0], w[1], lf());\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 1 3 4 1 2\n4 1 2 3 3 4 1 2\n4 3 2 1 3 4 1 2\n2 1 1 2 1 4 3 2 1 21\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(SelfReadingPattern, AClassPropertyReadsItselfBeforeAnyElementIsWritten) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class P;\n"
          "  int a [2] = '{1, 2};\n"
          "  int d [] = '{1, 2, 3};\n"
          "  int q [2][$] = '{'{1}, '{2, 3}};\n"
          "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "  static int s [2] = '{1, 2};\n"
          "  function void sw();\n"
          "    a = '{a[1], a[0]};\n"
          "    d = '{d[2], d[1]};\n"
          "    q = '{q[1], q[0]};\n"
          "    m = '{m[1], m[0]};\n"
          "    s = '{s[1], s[0]};\n"
          "  endfunction\n"
          "endclass\n"
          "module t;\n"
          "  P p = new;\n"
          "  P o = new;\n"
          "  initial begin\n"
          "    p.sw();\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", "
          "p.a[0], p.a[1], p.d.size(), p.d[0], p.d[1], p.q[0].size(), "
          "p.q[1].size(), p.q[1][0], p.m[0][0], p.m[1][1], P::s[0], P::s[1]);\n"
          "    o.a = '{o.a[1], o.a[0]};\n"
          "    o.q = '{o.q[1], o.q[0]};\n"
          "    $display(\"%0d %0d %0d %0d %0d\", o.a[0], o.a[1], "
          "o.q[0].size(), "
          "o.q[1].size(), o.q[1][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 1 2 3 2 2 1 1 3 2 2 1\n2 1 2 1 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayPatternSim, APatternWrittenThroughAnInstanceNameReplacesEachQueue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module u;\n"
                       "  int uq [2][$];\n"
                       "  initial uq[0].push_back(7);\n"
                       "  initial #2 $display(\"%0d %0d %0d %0d %0d\", "
                       "uq[0].size(), uq[0][0],\n"
                       "                      uq[1].size(), uq[1][0], "
                       "uq[1][1]);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  u inst();\n"
                       "  initial #1 inst.uq = '{'{1}, '{2, 3}};\n"
                       "endmodule\n",
                       f),
            "1 1 2 2 3\n");
  EXPECT_FALSE(f.has_errors);
}

struct KeyedProperty {
  std::string_view decl;
  std::string_view key;
  std::string_view other;
};

constexpr KeyedProperty kKeyedProperties[] = {
    {"int p [$][2]", "int", "byte"},
    {"int p [$][2]", "word_t", "C::cbyte_t"},
    {"word_t p [$][2]", "int", "nib_t"},
    {"cword_t p [$][2]", "C::cword_t", "C::cbyte_t"},
    {"nib_t p [$][2]", "C::cnib_t", "rev_t"},
    {"cnib_t p [$][2]", "nib_t", "rev_t"},
    {"pair_t p [$][2]", "pair_t", "byte_t"},
    {"row_t p [$]", "int", "byte"},
    {"e_t p [$][2]", "e_t", "int"},
};

std::string KeyedPropertyDesign(const KeyedProperty& property) {
  return std::format(
      "typedef int word_t;\n"
      "typedef logic [3:0] nib_t;\n"
      "typedef logic [0:3] rev_t;\n"
      "typedef logic [7:0] byte_t;\n"
      "typedef nib_t [1:0] pair_t;\n"
      "typedef int row_t [2];\n"
      "typedef enum {{ ZERO, ONE, TWO, THREE }} e_t;\n"
      "class C;\n"
      "  typedef int cword_t;\n"
      "  typedef byte cbyte_t;\n"
      "  typedef logic [3:0] cnib_t;\n"
      "  {0};\n"
      "endclass\n"
      "module t;\n"
      "  C c = new;\n"
      "  initial begin\n"
      "    c.p = '{{'{{{1}: ONE, default: TWO}}, '{{{2}: ONE, default: "
      "TWO}}}};\n"
      "    c.p.push_back('{{0: THREE, {1}: ONE, default: TWO}});\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", c.p[0][0], c.p[0][1],\n"
      "             c.p[1][0], c.p[1][1], c.p[2][0], c.p[2][1]);\n"
      "  end\n"
      "endmodule\n",
      property.decl, property.key, property.other);
}

TEST(ClassElementArrayPattern, ATypeKeyFillsTheElementsOfItsTypeInAProperty) {
  for (const KeyedProperty& property : kKeyedProperties)
    ExpectRunPrints(KeyedPropertyDesign(property), "1 1 2 2 3 1\n");
}

TEST(ClassElementArrayPattern, ATypeKeyFillsEachShapeOfAPropertysElement) {
  ExpectRunPrints(
      "class C;\n"
      "  int q [$][2][2];\n"
      "  int d [][2];\n"
      "  int e [][2][2];\n"
      "  int a [string][2];\n"
      "  int m [int][1:0][2:3];\n"
      "  int f [2][$][2];\n"
      "  int i [$][2] = '{'{int: 1, default: 2}, '{byte: 1, default: 2}};\n"
      "endclass\n"
      "module t;\n"
      "  C c = new;\n"
      "  initial begin\n"
      "    c.q.push_back('{int: 1, default: 2});\n"
      "    c.q.push_back('{byte: 1, default: 2});\n"
      "    c.q.push_back('{0: '{3, 4}, int: 1, default: 2});\n"
      "    c.d = '{'{int: 1, default: 2}, '{byte: 1, default: 2}};\n"
      "    c.e = '{'{int: 1, default: 2}, '{byte: 1, default: 2}};\n"
      "    c.a = '{\"k\": '{int: 1, default: 2}, \"n\": '{byte: 1, default: "
      "2}};\n"
      "    c.m = '{5: '{int: 1, default: 2}, 6: '{byte: 1, default: 2}};\n"
      "    c.f[1].push_back('{int: 1, default: 2});\n"
      "    c.f[1].push_back('{byte: 1, default: 2});\n"
      "    $display(\"%0d %0d %0d %0d\", c.q[0][0][0], c.q[0][1][1],\n"
      "             c.q[1][0][1], c.q[1][1][0]);\n"
      "    $display(\"%0d %0d %0d %0d\", c.q[2][0][0], c.q[2][0][1],\n"
      "             c.q[2][1][0], c.q[2][1][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", c.d[0][0], c.d[0][1], c.d[1][0], "
      "c.d[1][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", c.e[0][0][1], c.e[0][1][0],\n"
      "             c.e[1][0][0], c.e[1][1][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", c.a[\"k\"][0], c.a[\"k\"][1],\n"
      "             c.a[\"n\"][0], c.a[\"n\"][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", c.m[5][0][2], c.m[5][1][3],\n"
      "             c.m[6][0][3], c.m[6][1][2]);\n"
      "    $display(\"%0d %0d %0d %0d\", c.f[1][0][0], c.f[1][0][1],\n"
      "             c.f[1][1][0], c.f[1][1][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", c.i[0][0], c.i[0][1], c.i[1][0], "
      "c.i[1][1]);\n"
      "  end\n"
      "endmodule\n",
      "1 1 2 2\n3 4 1 1\n1 1 2 2\n1 1 2 2\n1 1 2 2\n1 1 2 2\n1 1 2 2\n"
      "1 1 2 2\n");
}

TEST(ClassElementArrayPattern, ATypeKeyIsMatchedWithTheTypeParametersActual) {
  ExpectRunPrints(
      "typedef enum { ZERO, ONE, TWO } e_t;\n"
      "class P #(type T = int);\n"
      "  T q [$][2];\n"
      "  T a [int][2];\n"
      "  T f [2][$][2];\n"
      "endclass\n"
      "module t;\n"
      "  P #(byte) b = new;\n"
      "  P #() i = new;\n"
      "  P #(e_t) e = new;\n"
      "  initial begin\n"
      "    b.q = '{'{byte: 1, default: 2}, '{int: 1, default: 2}};\n"
      "    b.a = '{3: '{byte: 1, default: 2}, 4: '{int: 1, default: 2}};\n"
      "    b.f[1].push_back('{byte: 1, default: 2});\n"
      "    b.f[1].push_back('{int: 1, default: 2});\n"
      "    i.q = '{'{byte: 1, default: 2}, '{int: 1, default: 2}};\n"
      "    i.a = '{3: '{byte: 1, default: 2}, 4: '{int: 1, default: 2}};\n"
      "    e.q = '{'{e_t: ONE, default: TWO}, '{int: ONE, default: TWO}};\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", b.q[0][1], b.q[1][0], "
      "b.a[3][1],\n"
      "             b.a[4][0], b.f[1][0][1], b.f[1][1][0]);\n"
      "    $display(\"%0d %0d %0d %0d\", i.q[0][1], i.q[1][0], i.a[3][1], "
      "i.a[4][0]);\n"
      "    $display(\"%0d %0d\", e.q[0][1], e.q[1][0]);\n"
      "  end\n"
      "endmodule\n",
      "1 2 1 2 1 2\n2 1 2 1\n1 2\n");
}

TEST(ClassElementArrayPattern, ATypeKeyFillsAStaticABareAndACopiedProperty) {
  ExpectRunPrints(
      "class S;\n"
      "  static int s [$][2];\n"
      "  int b [$][2];\n"
      "  int a [int][2];\n"
      "  function void put();\n"
      "    s.push_back('{int: 1, default: 2});\n"
      "    b.push_back('{byte: 1, default: 2});\n"
      "    b.push_back('{int: 1, default: 2});\n"
      "    a = '{7: '{int: 1, default: 2}, 8: '{byte: 1, default: 2}};\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  S h = new;\n"
      "  S k;\n"
      "  initial begin\n"
      "    h.put();\n"
      "    S::s.push_back('{byte: 1, default: 2});\n"
      "    S::s.push_back('{int: 1, default: 2});\n"
      "    k = new h;\n"
      "    k.b.push_back('{int: 3, default: 4});\n"
      "    k.a = '{9: '{int: 5, default: 6}};\n"
      "    $display(\"%0d %0d %0d\", S::s[0][1], S::s[1][0], S::s[2][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", h.b[0][0], h.b[1][1], h.a[7][1], "
      "h.a[8][0]);\n"
      "    $display(\"%0d %0d %0d %0d\", k.b[2][0], k.b[2][1], k.a[9][0], "
      "k.a[9][1]);\n"
      "  end\n"
      "endmodule\n",
      "1 2 1\n2 1 1 2\n3 3 5 5\n");
}

TEST(KeyedElementAssignment, KeysFillOneElementOfAQueueDynamicOrAssociative) {
  ExpectRunPrints(
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  int q [$][2] = '{'{0, 0}, '{0, 0}};\n"
      "  int d [][2] = '{'{0, 0}};\n"
      "  int a [string][2];\n"
      "  int r [$][3:2] = '{'{0, 0}};\n"
      "  int u [$][2:3] = '{'{0, 0}};\n"
      "  int m [$][2][2] = '{'{'{0, 0}, '{0, 0}}, '{'{0, 0}, '{0, 0}}};\n"
      "  int f [2][$][2];\n"
      "  initial begin\n"
      "    q[0] = '{0: 3, default: 4};\n"
      "    q[1] = '{int: 5, 1: 6};\n"
      "    d[0] = row_t'{1: 7, 0: 8};\n"
      "    a[\"k\"] = '{default: 9};\n"
      "    r[0] = '{3: 1, 2: 2};\n"
      "    u[0] = '{3: 1, 2: 2};\n"
      "    m[0] = '{1: '{1, 2}, default: 3};\n"
      "    m[1][1] = '{0: 4, default: 5};\n"
      "    f[1].push_back('{0, 0});\n"
      "    f[1][0] = '{0: 6, int: 7};\n"
      "    $display(\"%0d %0d %0d %0d\", q[0][0], q[0][1], q[1][0], q[1][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", d[0][0], d[0][1], a[\"k\"][0], "
      "a[\"k\"][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", r[0][3], r[0][2], u[0][3], u[0][2]);\n"
      "    $display(\"%0d %0d %0d %0d\", m[0][0][0], m[0][0][1], m[0][1][0],\n"
      "             m[0][1][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", m[1][0][0], m[1][0][1], m[1][1][0],\n"
      "             m[1][1][1]);\n"
      "    $display(\"%0d %0d\", f[1][0][0], f[1][0][1]);\n"
      "    q[0] = '{0: q[0][1], default: q[0][0]};\n"
      "    $display(\"%0d %0d\", q[0][0], q[0][1]);\n"
      "  end\n"
      "endmodule\n",
      "3 4 5 6\n8 7 9 9\n1 2 1 2\n3 3 1 2\n0 0 4 5\n6 7\n4 3\n");
}

TEST(KeyedElementAssignment, KeysFillOneElementInEachPlaceItIsDeclared) {
  ExpectRunPrints(
      "package pk;\n"
      "  int w [$][2] = '{'{0, 0}};\n"
      "endpackage\n"
      "class C;\n"
      "  int p [$][2] = '{'{0, 0}, '{0, 0}};\n"
      "  static int s [][2] = '{'{0, 0}};\n"
      "  function void put();\n"
      "    p[0] = '{1: 8, default: 9};\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C c = new;\n"
      "  function automatic void put();\n"
      "    int l [$][2] = '{'{0, 0}};\n"
      "    l[0] = '{0: 5, default: 6};\n"
      "    $display(\"%0d %0d\", l[0][0], l[0][1]);\n"
      "  endfunction\n"
      "  initial begin\n"
      "    put();\n"
      "    c.put();\n"
      "    c.p[1] = '{int: 3, default: 4};\n"
      "    C::s[0] = '{1: 3, 0: 4};\n"
      "    pk::w[0] = '{0: 1, default: 2};\n"
      "    $display(\"%0d %0d %0d %0d\", c.p[0][0], c.p[0][1], c.p[1][0], "
      "c.p[1][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", C::s[0][0], C::s[0][1], pk::w[0][0],\n"
      "             pk::w[0][1]);\n"
      "  end\n"
      "endmodule\n",
      "5 6\n9 8 3 3\n4 3 1 2\n");
}

struct ArrayOfPairs {
  std::string_view declared;
  std::string_view made;
  std::string_view element;
};

std::string KeyedAssignments(const ArrayOfPairs& array) {
  return std::format(
      "    {0}\n"
      "    {1} = '{{1: 5, 0: 6}};\n"
      "    $display(\"%0d %0d\", {1}[0], {1}[1]);\n"
      "    {1} = '{{int: 7, 1: 8}};\n"
      "    $display(\"%0d %0d\", {1}[0], {1}[1]);\n"
      "    {1} = '{{0: 3, default: 4}};\n"
      "    $display(\"%0d %0d\", {1}[0], {1}[1]);\n",
      array.made, array.element);
}

TEST(KeyedElementAssignment, EachKeyFillsAnElementOfEachArrayInABlockToo) {
  for (const ArrayOfPairs& array :
       {ArrayOfPairs{.declared = "int c [$][2];",
                     .made = "c.push_back('{0, 0});",
                     .element = "c[0]"},
        ArrayOfPairs{.declared = "int c [][2];",
                     .made = "c = new[1];",
                     .element = "c[0]"},
        ArrayOfPairs{.declared = "int c [string][2];",
                     .made = "",
                     .element = "c[\"k\"]"}}) {
    const std::string kBody = KeyedAssignments(array);
    for (const std::string& src :
         {std::format("module t;\n"
                      "  {}\n"
                      "  initial begin\n{}  end\n"
                      "endmodule\n",
                      array.declared, kBody),
          std::format("module t;\n"
                      "  initial begin\n"
                      "    automatic {}\n{}"
                      "  end\n"
                      "endmodule\n",
                      array.declared, kBody),
          std::format("module t;\n"
                      "  initial begin : b\n"
                      "    static {}\n{}"
                      "  end\n"
                      "endmodule\n",
                      array.declared, kBody),
          std::format("module t;\n"
                      "  function automatic void put();\n"
                      "    {}\n{}"
                      "  endfunction\n"
                      "  initial put();\n"
                      "endmodule\n",
                      array.declared, kBody)}) {
      SCOPED_TRACE(src);
      ExpectRunPrints(src, "6 5\n7 8\n3 4\n");
    }
  }
}

TEST(ReplicatedPatternToQueue, EachRepeatedItemIsAnElement) {
  ExpectRunPrints(
      "module t;\n"
      "  parameter int N = 3;\n"
      "  typedef int iq_t [$];\n"
      "  typedef int U [2];\n"
      "  int q [$] = '{N{7}};\n"
      "  int d [] = '{2{7, 8}};\n"
      "  iq_t k = iq_t'{3{2}};\n"
      "  int p [$], e [];\n"
      "  int f [3];\n"
      "  int b, c;\n"
      "  initial begin\n"
      "    $display(\"%0d %0d %0d\", q.size(), q[0], q[2]);\n"
      "    $display(\"%0d %0d %0d %0d %0d\", d.size(), d[0], d[1], d[2], "
      "d[3]);\n"
      "    $display(\"%0d %0d %0d\", k.size(), k[0], k[2]);\n"
      "    p = '{2{1, 2}};\n"
      "    e = '{N{9}};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", p.size(), p[0], p[1], p[2], "
      "p[3]);\n"
      "    $display(\"%0d %0d %0d\", e.size(), e[0], e[2]);\n"
      "    p = iq_t'{2{4}};\n"
      "    $display(\"%0d %0d %0d\", p.size(), p[0], p[1]);\n"
      "    f = {1, U'{2{5}}};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "    U'{b, c} = '{2{8}};\n"
      "    $display(\"%0d %0d\", b, c);\n"
      "  end\n"
      "endmodule\n",
      "3 7 7\n4 7 8 7 8\n3 2 2\n4 1 2 1 2\n3 9 9\n2 4 4\n1 5 5\n8 8\n");
}

TEST(ReplicatedPatternToQueue, EachRepeatedItemIsAnElementOfAnElementArray) {
  ExpectRunPrints(
      "module t;\n"
      "  int r [$][2] = '{2{'{2{4}}}};\n"
      "  int v [][$] = '{2{'{3{5}}}};\n"
      "  int a [string][2] = '{\"k\": '{2{6}}};\n"
      "  int w [2][$];\n"
      "  initial begin\n"
      "    $display(\"%0d %0d %0d %0d %0d\", r.size(), r[0][0], r[0][1], "
      "r[1][0],\n"
      "             r[1][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", v.size(), v[1].size(), v[0][0], "
      "v[1][2]);\n"
      "    $display(\"%0d %0d\", a[\"k\"][0], a[\"k\"][1]);\n"
      "    r = '{3{'{1, 2}}};\n"
      "    r.push_back('{2{3}});\n"
      "    r[0] = '{2{7}};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", r.size(), r[0][0], r[0][1], "
      "r[2][1],\n"
      "             r[3][1]);\n"
      "    w = '{'{2{8}}, '{1{9}}};\n"
      "    $display(\"%0d %0d %0d %0d\", w[0].size(), w[0][1], w[1].size(), "
      "w[1][0]);\n"
      "  end\n"
      "endmodule\n",
      "2 4 4 4 4\n2 3 5 5\n6 6\n4 7 7 2 3\n2 8 1 9\n");
}

TEST(ReplicatedPatternToQueue, EachRepeatedItemIsAnElementInEachPlace) {
  ExpectRunPrints(
      "package pk;\n"
      "  int w [$] = '{2{6}};\n"
      "endpackage\n"
      "class C;\n"
      "  int p [$] = '{2{3}};\n"
      "  static int s [$] = '{3{1}};\n"
      "endclass\n"
      "module t;\n"
      "  C c = new;\n"
      "  function automatic int total(int z [$]);\n"
      "    return z.size() * 100 + z.sum();\n"
      "  endfunction\n"
      "  initial begin\n"
      "    automatic int l [$] = '{2{5}};\n"
      "    $display(\"%0d %0d %0d %0d\", pk::w.size(), pk::w[1], l.size(), "
      "l[1]);\n"
      "    $display(\"%0d %0d %0d %0d\", c.p.size(), c.p[1], C::s.size(), "
      "C::s[2]);\n"
      "    c.p = '{3{4}};\n"
      "    $display(\"%0d %0d\", c.p.size(), c.p[2]);\n"
      "    $display(\"%0d\", total('{2{4}}));\n"
      "  end\n"
      "endmodule\n",
      "2 6 2 5\n2 3 3 1\n3 4\n208\n");
}

TEST(SelfReadingPattern, AQueueOfArraysReadsItsRowsBeforeTheyAreReplaced) {
  ExpectRunPrints(
      "class P;\n"
      "  int q [$][2] = '{'{1, 2}, '{3, 4}};\n"
      "  function void sw();\n"
      "    q = '{q[1], q[0]};\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int q [$][2] = '{'{1, 2}, '{3, 4}};\n"
      "  int d [][2] = '{'{1, 2}, '{3, 4}};\n"
      "  int v [$][$] = '{'{1}, '{2, 3}};\n"
      "  int x [$][2][2] = '{'{'{1, 2}, '{3, 4}}};\n"
      "  P p = new;\n"
      "  initial begin\n"
      "    q = '{q[1], q[0], q[1]};\n"
      "    d = '{'{d[1][1], d[0][0]}, '{d[0][1], d[1][0]}};\n"
      "    v = '{v[1], v[0]};\n"
      "    x[0] = '{x[0][1], x[0][0]};\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", q.size(), q[0][0], "
      "q[0][1],\n"
      "             q[1][0], q[1][1], q[2][0], q[2][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", d[0][0], d[0][1], d[1][0], d[1][1]);\n"
      "    $display(\"%0d %0d %0d %0d %0d\", v[0].size(), v[1].size(), "
      "v[0][0],\n"
      "             v[0][1], v[1][0]);\n"
      "    $display(\"%0d %0d %0d %0d\", x[0][0][0], x[0][0][1], x[0][1][0],\n"
      "             x[0][1][1]);\n"
      "    p.sw();\n"
      "    $display(\"%0d %0d %0d %0d\", p.q[0][0], p.q[0][1], p.q[1][0], "
      "p.q[1][1]);\n"
      "    p.q = '{p.q[1], p.q[1]};\n"
      "    $display(\"%0d %0d %0d %0d\", p.q[0][0], p.q[0][1], p.q[1][0], "
      "p.q[1][1]);\n"
      "  end\n"
      "endmodule\n",
      "3 3 4 1 2 3 4\n4 1 2 3\n2 1 2 3 1\n3 4 1 2\n3 4 1 2\n1 2 1 2\n");
}

TEST(SelfReadingPattern, ADynamicArrayAndARowReadTheirOwnRowsFirst) {
  ExpectRunPrints(
      "module t;\n"
      "  int d [][2] = '{'{1, 2}, '{3, 4}};\n"
      "  int v [][$] = '{'{1}, '{2, 3}};\n"
      "  int t [$][$][$] = '{'{'{1}, '{2, 3}}, '{'{9}}};\n"
      "  initial begin\n"
      "    d = '{d[1], d[0], d[1]};\n"
      "    v = '{v[1], v[0]};\n"
      "    t[0] = '{t[0][1], t[0][0]};\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", d.size(), d[0][0], "
      "d[0][1],\n"
      "             d[1][0], d[1][1], d[2][0], d[2][1]);\n"
      "    $display(\"%0d %0d %0d %0d %0d\", v[0].size(), v[1].size(), "
      "v[0][0],\n"
      "             v[0][1], v[1][0]);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", t[0][0].size(), "
      "t[0][1].size(),\n"
      "             t[0][0][0], t[0][0][1], t[0][1][0], t[1][0][0]);\n"
      "  end\n"
      "endmodule\n",
      "3 3 4 1 2 3 4\n2 1 2 3 1\n2 1 2 3 1 9\n");
}

}  // namespace
