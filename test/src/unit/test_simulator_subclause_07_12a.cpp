#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "builders_ast.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_array_method_places.h"
#include "helpers_queue.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "lexer/token.h"
#include "simulator/eval_array.h"
#include "simulator/evaluation.h"

using namespace delta;

namespace {

TEST(DynArrayMethod, SizeProperty) {
  SimFixture f;
  MakeDynArray(f, "d", {1, 2, 3});
  Logic4Vec out{};
  bool ok = TryEvalArrayProperty("d", "size", f.ctx, f.arena, out);
  ASSERT_TRUE(ok);
  EXPECT_EQ(out.ToUint64(), 3u);
}

TEST(ArrayMethodWithClause, DefaultIteratorNameIsItem) {
  SimFixture f;
  MakeDynArray(f, "arr", {10, 20, 30, 40});

  auto* pred = MakeBinary(f.arena, TokenKind::kGt, MakeId(f.arena, "item"),
                          MakeInt(f.arena, 25));
  auto* call = MakeMethodCall(f.arena, "arr", "find", {});
  call->with_expr = pred;
  std::vector<Logic4Vec> out;
  bool ok = TryCollectLocatorResult(call, f.ctx, f.arena, out);
  ASSERT_TRUE(ok);
  ASSERT_EQ(out.size(), 2u);
  EXPECT_EQ(out[0].ToUint64(), 30u);
  EXPECT_EQ(out[1].ToUint64(), 40u);
}

TEST(ArrayMethodWithClause, IteratorScopeLimitedToWithClause) {
  SimFixture f;
  MakeDynArray(f, "arr", {10, 20, 30});
  MakeVar(f, "item", 32, 999);

  auto* pred = MakeBinary(f.arena, TokenKind::kGt, MakeId(f.arena, "item"),
                          MakeInt(f.arena, 15));
  auto* call = MakeMethodCall(f.arena, "arr", "find", {});
  call->with_expr = pred;
  std::vector<Logic4Vec> out;
  TryCollectLocatorResult(call, f.ctx, f.arena, out);

  auto* outer_item = f.ctx.FindVariable("item");
  ASSERT_NE(outer_item, nullptr);
  EXPECT_EQ(outer_item->value.ToUint64(), 999u);
}

TEST(ArrayMethodWithClause, DefaultIndexNameIsIndex) {
  SimFixture f;
  MakeDynArray(f, "arr", {50, 60, 70, 80});

  auto* pred = MakeBinary(f.arena, TokenKind::kGt,
                          MakeId(f.arena, "item.index"), MakeInt(f.arena, 1));
  auto* call = MakeMethodCall(f.arena, "arr", "find", {});
  call->with_expr = pred;
  std::vector<Logic4Vec> out;
  bool ok = TryCollectLocatorResult(call, f.ctx, f.arena, out);
  ASSERT_TRUE(ok);
  ASSERT_EQ(out.size(), 2u);
  EXPECT_EQ(out[0].ToUint64(), 70u);
  EXPECT_EQ(out[1].ToUint64(), 80u);
}

TEST(ArrayMethodWithClause, CustomIteratorNameBindsElement) {
  SimFixture f;
  MakeDynArray(f, "arr", {10, 20, 30, 40});

  auto* pred = MakeBinary(f.arena, TokenKind::kGt, MakeId(f.arena, "x"),
                          MakeInt(f.arena, 25));
  auto* call = MakeMethodCall(f.arena, "arr", "find", {MakeId(f.arena, "x")});
  call->with_expr = pred;
  std::vector<Logic4Vec> out;
  bool ok = TryCollectLocatorResult(call, f.ctx, f.arena, out);
  ASSERT_TRUE(ok);
  ASSERT_EQ(out.size(), 2u);
  EXPECT_EQ(out[0].ToUint64(), 30u);
  EXPECT_EQ(out[1].ToUint64(), 40u);
}

TEST(ArrayMethodWithClause, CustomIndexNameSelectsByPosition) {
  SimFixture f;
  MakeDynArray(f, "arr", {50, 60, 70, 80});

  auto* pred = MakeBinary(f.arena, TokenKind::kGt, MakeId(f.arena, "x.idx"),
                          MakeInt(f.arena, 1));
  auto* call = MakeMethodCall(f.arena, "arr", "find",
                              {MakeId(f.arena, "x"), MakeId(f.arena, "idx")});
  call->with_expr = pred;
  std::vector<Logic4Vec> out;
  bool ok = TryCollectLocatorResult(call, f.ctx, f.arena, out);
  ASSERT_TRUE(ok);
  ASSERT_EQ(out.size(), 2u);
  EXPECT_EQ(out[0].ToUint64(), 70u);
  EXPECT_EQ(out[1].ToUint64(), 80u);
}

TEST(ArrayMethodWithClause, IteratorArgumentWithoutWithClauseIsError) {
  SimFixture f;
  MakeDynArray(f, "arr", {1, 2, 3});

  auto* call = MakeMethodCall(f.arena, "arr", "find", {MakeId(f.arena, "x")});
  std::vector<Logic4Vec> out;
  bool ok = TryCollectLocatorResult(call, f.ctx, f.arena, out);
  EXPECT_FALSE(ok);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "iterator argument without 'with' clause", 0,
                            "7.12"));
}

TEST(ArrayMethodWithClause, WithClauseOverDynamicArrayEndToEnd) {
  uint64_t r = RunAndGet(
      "module m;\n"
      "  int q[] = { 1, 2, 3, 4 };\n"
      "  int r;\n"
      "  initial r = q.sum() with (item * 2);\n"
      "endmodule\n",
      "r");
  EXPECT_EQ(r, 20u);
}

TEST(ArrayMethodWithClause, WithClauseOverFixedArrayEndToEnd) {
  uint64_t r = RunAndGet(
      "module m;\n"
      "  logic [7:0] a [0:2] = '{ 8'd10, 8'd20, 8'd30 };\n"
      "  int r;\n"
      "  initial r = a.sum() with (item + 1);\n"
      "endmodule\n",
      "r");
  EXPECT_EQ(r, 63u);
}

TEST(ArrayMethodWithClause, DefaultIndexNameEndToEnd) {
  uint64_t r = RunAndGet(
      "module m;\n"
      "  int q[] = { 50, 60, 70 };\n"
      "  int r;\n"
      "  initial r = q.sum() with (item.index);\n"
      "endmodule\n",
      "r");
  EXPECT_EQ(r, 3u);
}

TEST(ArrayMethodWithClause, CustomIteratorNameEndToEnd) {
  uint64_t r = RunAndGet(
      "module m;\n"
      "  int q[] = { 1, 2, 3 };\n"
      "  int r;\n"
      "  initial r = q.sum(x) with (x * 10);\n"
      "endmodule\n",
      "r");
  EXPECT_EQ(r, 60u);
}

TEST(ArrayMethodWithClause, LocatorIteratorWithoutWithNames7_12) {
  SimFixture f;
  MakeDynArray(f, "arr", {7, 8});
  auto* call = MakeMethodCall(f.arena, "arr", "find", {MakeId(f.arena, "e")});
  std::vector<Logic4Vec> out;
  TryCollectLocatorResult(call, f.ctx, f.arena, out);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "iterator argument without 'with' clause", 0,
                            "7.12"));
}

TEST(ArrayMethodWithClause, OrderingIteratorWithoutWithNames7_12) {
  SimFixture f;
  MakeDynArray(f, "arr", {9, 4});
  auto* call = MakeMethodCall(f.arena, "arr", "sort", {MakeId(f.arena, "e")});
  TryExecArrayMethodStmt(call, f.ctx, f.arena);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "iterator argument without 'with' clause", 0,
                            "7.12"));
}

TEST(ArrayMethodsSim, ManipulationMethodsOnAQueueProperty) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C;\n"
      "    int q[$];\n"
      "    function void fill(); q = {7, 2, 9}; endfunction\n"
      "    function int big(); int b[$]; b = q.find with (item > 5);\n"
      "      return b.size() * 100 + q.sum(); endfunction\n"
      "  endclass\n"
      "  C h; int b[$];\n"
      "  initial begin\n"
      "    h = new; h.fill();\n"
      "    b = h.q.find with (item > 5);\n"
      "    $display(\"%0d %0d %0d %0d\", h.big(), h.q.sum(), b.size(), b[1]);\n"
      "    h.q.sort();\n"
      "    $display(\"%0d %0d %0d\", h.q[0], h.q[1], h.q[2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "218 18 2 9\n2 7 9\n");
}

TEST(ArrayMethodsSim, ALocatorOnAQueuePropertyPrintsTheElementsItFinds) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int q[$];\n"
                       "  endclass\n"
                       "  C h;\n"
                       "  initial begin\n"
                       "    h = new;\n"
                       "    h.q = {7, 2, 9};\n"
                       "    $display(\"%p\", h.q.find with (item > 5));\n"
                       "    $display(\"%p\", h.q.find with (item > 9));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{7, 9}\n'{}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayMethodsSim, ReadingMethodsOnArrayPropertiesThroughAHandle) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C;\n"
      "    int d[];\n"
      "    int f[4];\n"
      "    function void fill(); d = new[3]; d[0] = 7; d[1] = 2; d[2] = 9;\n"
      "      f[0] = 5; f[1] = 1; f[2] = 8; f[3] = 3;\n"
      "    endfunction\n"
      "  endclass\n"
      "  C h; int mx[$], ix[$], mn[$];\n"
      "  initial begin\n"
      "    h = new; h.fill();\n"
      "    mx = h.d.max; ix = h.f.find_first_index with (item > 6);\n"
      "    mn = h.f.min;\n"
      "    $display(\"%0d %0d %0d %0d\", mx[0], ix[0], mn[0], h.f.sum());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "9 2 1 17\n");
}

TEST(ArrayMethodsSim, FixedArrayPropertiesOfStringsAndRealsKeepTheirType) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C;\n"
      "    string s[2];\n"
      "    real r[2];\n"
      "    function void fill(); s[0] = \"b\"; s[1] = \"abc\";\n"
      "      r[0] = -1.5; r[1] = 0.25;\n"
      "    endfunction\n"
      "  endclass\n"
      "  C h; string ms[$]; real mr[$];\n"
      "  initial begin\n"
      "    h = new; h.fill();\n"
      "    ms = h.s.max; mr = h.r.max;\n"
      "    $display(\"%s %.2f\", ms[0], mr[0]);\n"
      "    ms = h.s.find_first with (item < \"b\");\n"
      "    mr = h.r.find_first with (item < 0.0);\n"
      "    $display(\"%s %.2f\", ms[0], mr[0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "b 0.25\nabc -1.50\n");
}

TEST(ArrayMethodsSim, MethodResultIsAReceiver) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string SA[5] = '{\"a\", \"b\", \"a\", \"c\", \"b\"};\n"
      "  int IA[int], q[$];\n"
      "  initial begin\n"
      "    IA[0] = 9; IA[1] = 2; IA[2] = 9; IA[3] = 5;\n"
      "    q = IA.find(x) with (x > 5).unique;\n"
      "    $display(\"%0d %0d %0d %0d %0d\", SA.unique().size(), q.size(),\n"
      "             q[0], IA.min()[0], IA.find() with (item == 9).size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "3 1 9 2 2\n");
}

TEST(ArrayMethodsSim, MethodResultElementKeepsItsSign) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int IA[int];\n"
      "  initial begin\n"
      "    IA[0] = -3;\n"
      "    $display(\"%0d %0d\", IA.min()[0], IA.min()[0] < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "-3 1\n");
}

TEST(ArrayMethodSim, ClauseExamplesSelectAfterTheCallOrTheWithClause) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string SA [10]; int uv, IA [int], qi [$];\n"
                       "  initial begin\n"
                       "    foreach (SA[i]) SA[i] = (i < 4) ? \"a\" : \"b\";\n"
                       "    IA[1] = 7; IA[2] = 3; IA[3] = 9; IA[4] = 7;\n"
                       "    uv = SA.unique().size();\n"
                       "    qi = IA.find(x) with (x > 5).unique;\n"
                       "    $display(\"%0d %0d %0d\", uv, qi.size(), "
                       "IA.find(x) with (x > 5).size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 2 3\n");
}

TEST(ArrayMethodIterator, SortCallsAStringMethodOfTheIterator) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string s[3] = '{\"ccc\", \"a\", \"BB\"};\n"
                       "  string d[] = '{\"ccc\", \"a\", \"BB\"};\n"
                       "  string q[$] = '{\"ccc\", \"a\", \"BB\"};\n"
                       "  initial begin\n"
                       "    s.sort with (item.len()); $display(\"%s %s %s\", "
                       "s[0], s[1], s[2]);\n"
                       "    s.rsort(x) with (x.tolower()); $display(\"%s %s "
                       "%s\", s[0], s[1], s[2]);\n"
                       "    d.sort with (item.len()); $display(\"%s %s %s\", "
                       "d[0], d[1], d[2]);\n"
                       "    d.rsort(x) with (x.tolower); $display(\"%s %s "
                       "%s\", d[0], d[1], d[2]);\n"
                       "    q.sort with (item.len()); $display(\"%s %s %s\", "
                       "q[0], q[1], q[2]);\n"
                       "    q.rsort(x) with (x.tolower()); $display(\"%s %s "
                       "%s\", q[0], q[1], q[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "a BB ccc\nccc BB a\na BB ccc\nccc BB a\na BB ccc\nccc BB a\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayMethodIterator, AReductionCallsAStringMethodOfTheIterator) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  string s[3] = '{\"ccc\", \"a\", \"BB\"};\n"
          "  string d[] = '{\"ccc\", \"a\", \"BB\"};\n"
          "  string q[$] = '{\"ccc\", \"a\", \"BB\"};\n"
          "  string a[int];\n"
          "  initial begin\n"
          "    a[4] = \"ccc\"; a[5] = \"a\"; a[6] = \"BB\";\n"
          "    $display(\"%0d %0d %0d %0d\", s.sum with (item.len()),\n"
          "             d.product with (item.len()), q.sum(x) with (x.len()),\n"
          "             a.product with (item.len()));\n"
          "  end\n"
          "endmodule\n",
          f),
      "6 6 6 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayMethodIterator,
     AnAssociativeArraysMethodsCallAStringMethodOfTheIterator) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string a[int], k[string];\n"
                       "  int i[$], m[int], n[string];\n"
                       "  string v[$];\n"
                       "  initial begin\n"
                       "    a[4] = \"ccc\"; a[5] = \"a\"; a[6] = \"BB\";\n"
                       "    k[\"p\"] = \"xyz\"; k[\"r\"] = \"w\";\n"
                       "    i = a.find_index with (item.len() == 2);\n"
                       "    v = k.max(x) with (x.len());\n"
                       "    $display(\"%0d %s\", i[0], v[0]);\n"
                       "    m = a.map with (item.len());\n"
                       "    n = k.map(x) with (x.len());\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", m[4], m[5], "
                       "m[6], n[\"p\"], n[\"r\"]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "6 xyz\n3 1 2 3 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayMethodIterator, AClassPropertysSortCallsAStringMethodOfTheIterator) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  string s[3];\n"
                 "endclass\n"
                 "module t;\n"
                 "  C c = new;\n"
                 "  initial begin\n"
                 "    c.s[0] = \"ccc\"; c.s[1] = \"a\"; c.s[2] = \"BB\";\n"
                 "    c.s.sort with (item.len());\n"
                 "    $display(\"%s %s %s\", c.s[0], c.s[1], c.s[2]);\n"
                 "    c.s.rsort(x) with (x.tolower());\n"
                 "    $display(\"%s %s %s\", c.s[0], c.s[1], c.s[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "a BB ccc\nccc BB a\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayMethodIterator, ARowsStringsOfANamedTypeCallTheirMethods) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef string name_t;\n"
                 "  name_t m[2][2] = '{'{\"a\", \"bb\"}, '{\"ccc\", \"d\"}};\n"
                 "  int i[$];\n"
                 "  initial begin\n"
                 "    i = m.find_index with (item[0].len() > 1);\n"
                 "    $display(\"%0d %0d\", i.size(), i[0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayMethodIterator, TheIteratorOverRealsIsReal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  real s[3] = '{2.5, -1.0, 0.25};\n"
                       "  real q[$] = '{2.5, -1.0, 0.25};\n"
                       "  initial begin\n"
                       "    s.sort with (item < 0.0 ? 9 : item);\n"
                       "    $display(\"%g %g %g\", s[0], s[1], s[2]);\n"
                       "    q.sort with (-item);\n"
                       "    $display(\"%g %g %g\", q[0], q[1], q[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0.25 2.5 -1\n2.5 0.25 -1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kPackageOfArrays =
    "package p;\n"
    "  int f[3] = '{3, 1, 2};\n"
    "  int d[] = '{3, 1, 2};\n"
    "  int q[$] = '{3, 1, 2};\n"
    "  int a[int] = '{5: 4, 9: 7};\n"
    "endpackage\n";

struct PackageReduction {
  std::string_view array;
  std::string_view printed;
};

TEST(PackageArrayMethod, EachReductionTakesTheValuesOfItsWithClause) {
  for (const PackageReduction& reduced :
       {PackageReduction{.array = "f", .printed = "12 24 8 12 5\n"},
        PackageReduction{.array = "d", .printed = "12 24 8 12 5\n"},
        PackageReduction{.array = "a", .printed = "22 40 12 28 13\n"}}) {
    const std::string kSource = std::format(
        "{0}"
        "module t;\n"
        "  initial begin\n"
        "    $display(\"%0d %0d %0d %0d %0d\",\n"
        "             p::{1}.sum with (item * 2),\n"
        "             p::{1}.product with (item + 1),\n"
        "             p::{1}.and with (item | 8),\n"
        "             p::{1}.or with (item * 4),\n"
        "             p::{1}.xor with (item + 1));\n"
        "    $display(\"%0d %0d %0d %0d %0d\",\n"
        "             p::{1}.sum(x) with (x * 2),\n"
        "             p::{1}.product(x) with (x + 1),\n"
        "             p::{1}.and(x) with (x | 8),\n"
        "             p::{1}.or(x) with (x * 4),\n"
        "             p::{1}.xor(x) with (x + 1));\n"
        "  end\n"
        "endmodule\n",
        kPackageOfArrays, reduced.array);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), std::format("{0}{0}", reduced.printed));
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(PackageArrayMethod, ASortOrdersByTheValuesOfItsWithClause) {
  for (std::string_view array : {"f", "d", "q"}) {
    const std::string kSource = std::format(
        "{0}"
        "module t;\n"
        "  task show();\n"
        "    $write(\"%0d%0d%0d \", p::{1}[0], p::{1}[1], p::{1}[2]);\n"
        "  endtask\n"
        "  initial begin\n"
        "    p::{1}.sort with (-item);\n"
        "    show();\n"
        "    p::{1}.rsort with (-item);\n"
        "    show();\n"
        "    p::{1}.sort(x) with (-x);\n"
        "    show();\n"
        "    p::{1}.rsort(x) with (-x);\n"
        "    show();\n"
        "    $display;\n"
        "  end\n"
        "endmodule\n",
        kPackageOfArrays, array);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "321 123 321 123 \n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

std::string OnEveryPropertyName(const std::string& statements, SimFixture& f) {
  const std::string kDesign =
      "class H;\n"
      "  int f[3];\n"
      "  int d[];\n"
      "  int q[$];\n"
      "  int a[int];\n"
      "  int n;\n"
      "  function void fill();\n"
      "    f = '{3, 1, 2}; d = '{3, 1, 2}; q = {3, 1, 2};\n"
      "    a[5] = 4; a[9] = 7;\n"
      "  endfunction\n"
      "  function void bare();\n    " +
      EveryMarkReplaced(statements, "{X}", "") +
      "\n  endfunction\n"
      "  function void own();\n    " +
      EveryMarkReplaced(statements, "{X}", "this.") +
      "\n  endfunction\n"
      "  function void show();\n"
      "    foreach (f[i]) $write(\"%0d\", f[i]);\n"
      "    $write(\"|\");\n"
      "    foreach (d[i]) $write(\"%0d\", d[i]);\n"
      "    $write(\"|\");\n"
      "    foreach (q[i]) $write(\"%0d\", q[i]);\n"
      "    $display(\"|%0d\", a.size());\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  H h = new;\n"
      "  initial begin\n"
      "    h.fill();\n    " +
      EveryMarkReplaced(statements, "{X}", "h.") +
      "\n    h.show();\n"
      "    h.fill(); h.bare(); h.show();\n"
      "    h.fill(); h.own(); h.show();\n"
      "  end\n"
      "endmodule\n";
  return RunCapture(kDesign, f);
}

struct PropertyMethodCase {
  const char* statements;
  const char* printed;
};

class PropertyMethodWithoutParentheses
    : public testing::TestWithParam<PropertyMethodCase> {};

TEST_P(PropertyMethodWithoutParentheses, ActsOnTheArrayUnderEachOfItsNames) {
  const std::string kPrinted = GetParam().printed;
  SimFixture f;
  EXPECT_EQ(OnEveryPropertyName(GetParam().statements, f),
            kPrinted + kPrinted + kPrinted);
  EXPECT_FALSE(f.diag.HasErrors());
}

INSTANTIATE_TEST_SUITE_P(
    ArrayMethods, PropertyMethodWithoutParentheses,
    testing::Values(
        PropertyMethodCase{"{X}f.sort with (-item); {X}d.rsort with (-item); "
                           "{X}q.sort with (-item);",
                           "321|123|321|2\n"},
        PropertyMethodCase{"{X}f.sort; {X}d.rsort; {X}q.reverse;",
                           "123|321|213|2\n"},
        PropertyMethodCase{"{X}d.delete; {X}q.delete; {X}a.delete;",
                           "312|||0\n"},
        PropertyMethodCase{"{X}n = {X}q.pop_front; "
                           "{X}n = {X}n * 10 + {X}q.pop_back; "
                           "$display(\"%0d\", {X}n);",
                           "32\n312|312|1|2\n"},
        PropertyMethodCase{"$display(\"%0d %0d %0d %0d\", {X}f.sum, "
                           "{X}d.product, {X}q.or, {X}a.sum);",
                           "6 6 3 11\n312|312|312|2\n"},
        PropertyMethodCase{"$display(\"%0d %0d %0d %0d\", "
                           "{X}f.sum with (item * 2), "
                           "{X}d.xor with (item + 4), "
                           "{X}q.and with (item | 8), "
                           "{X}a.sum with (item * 2));",
                           "12 4 8 22\n312|312|312|2\n"},
        PropertyMethodCase{"$display(\"%0d %0d %0d\", {X}d.size, {X}q.size, "
                           "{X}a.num);",
                           "3 3 2\n312|312|312|2\n"},
        PropertyMethodCase{"{X}n = 0;\n"
                           "    repeat (16) begin\n"
                           "      {X}f.sort; {X}f.shuffle;\n"
                           "      if ({X}f[0] != 1 || {X}f[2] != 3) {X}n = 1;\n"
                           "    end\n"
                           "    {X}f.sort; $display(\"%0d\", {X}n);",
                           "1\n123|312|312|2\n"}));

}  // namespace
