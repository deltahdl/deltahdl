#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_array_method_places.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ArrayMethodValidation, NameNoMethodOfTheArraysKindIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int fx[3];\n"
      "  int dy[];\n"
      "  int aa[string];\n"
      "  int q[$];\n"
      "  int n;\n"
      "  initial begin\n"
      "    q.foo();\n"
      "    dy.push_back(1);\n"
      "    aa.pop_front();\n"
      "    n = fx.size();\n"
      "    q.h.run();\n"
      "    q.push_back(1);\n"
      "    dy.delete();\n"
      "    n = aa.exists(\"a\");\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(
      diags, "'foo' is not a built-in method of the queue 'q'", 8, "7.10.2"));
  EXPECT_TRUE(ReportedError(
      diags, "'push_back' is not a built-in method of the dynamic array 'dy'",
      9, "7.5"));
  EXPECT_TRUE(ReportedError(
      diags,
      "'pop_front' is not a built-in method of the associative array 'aa'", 10,
      "7.9"));
  EXPECT_TRUE(ReportedError(
      diags, "'size' is not a built-in method of the fixed-size array 'fx'", 11,
      "7.12"));
  EXPECT_TRUE(ReportedError(
      diags, "'h' is not a built-in method of the queue 'q'", 12, "7.10.2"));
  for (const auto& d : diags) {
    EXPECT_FALSE(d.loc.line >= 13 && d.loc.line <= 15)
        << d.loc.line << ": " << d.message;
  }
}

TEST(ArrayMethodValidation, AMemberArraysNameOfNoMethodIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct { int q[$]; int fx[2]; rand int ra[2]; } s_t;\n"
      "  class C; int q[$]; int aa[string]; rand int ra[2]; endclass\n"
      "  s_t s; C h = new; int n;\n"
      "  initial begin\n"
      "    s.q.foo();\n"
      "    h.q.bar();\n"
      "    s.fx.delete();\n"
      "    h.aa.pop_front();\n"
      "    h.ra.baz();\n"
      "    s.ra.rand_mode(0);\n"
      "    s.q.delete();\n"
      "    n = h.q.size();\n"
      "    n = h.aa.num();\n"
      "    s.fx.sort();\n"
      "    h.ra.rand_mode(0);\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(
      diags, "'foo' is not a built-in method of the queue 's.q'", 6, "7.10.2"));
  EXPECT_TRUE(ReportedError(
      diags, "'bar' is not a built-in method of the queue 'h.q'", 7, "7.10.2"));
  EXPECT_TRUE(ReportedError(
      diags, "'delete' is not a built-in method of the fixed-size array 's.fx'",
      8, "7.12"));
  EXPECT_TRUE(ReportedError(
      diags,
      "'pop_front' is not a built-in method of the associative array 'h.aa'", 9,
      "7.9"));
  EXPECT_TRUE(ReportedError(
      diags, "'baz' is not a built-in method of the fixed-size array 'h.ra'",
      10, "7.12"));
  EXPECT_TRUE(ReportedError(
      diags,
      "'rand_mode' is not a built-in method of the fixed-size array 's.ra'", 11,
      "7.12"));
  for (const auto& d : diags) {
    EXPECT_FALSE(d.loc.line >= 12 && d.loc.line <= 16)
        << d.loc.line << ": " << d.message;
  }
}

TEST(ArrayMethodValidation, AMembersNamedIndexTypeMakesItAssociative) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef int idx_t;\n"
      "  class K; endclass\n"
      "  class C; int bt[idx_t]; int bk[K]; endclass\n"
      "  C h = new; int n;\n"
      "  initial begin\n"
      "    n = h.bt.num();\n"
      "    n = h.bk.num();\n"
      "  end\n"
      "endmodule\n",
      f);
  for (const auto& d : f.diag.Diagnostics()) {
    EXPECT_FALSE(d.loc.line >= 7 && d.loc.line <= 8)
        << d.loc.line << ": " << d.message;
  }
}

TEST(ArrayMethodValidation, AClassTypeParameterDimensionMakesItAssociative) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  class Box #(type T = int, int N = 3); int m[T]; int f[N]; endclass\n"
      "  class Sub extends Box #(string); endclass\n"
      "  Box #(string, 6) b = new; Sub s = new; int n;\n"
      "  initial begin\n"
      "    n = b.m.num();\n"
      "    n = s.m.num();\n"
      "    n = b.f.num();\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(
      diags, "'num' is not a built-in method of the fixed-size array 'b.f'", 8,
      "7.12"));
  for (const auto& d : diags) {
    EXPECT_FALSE(d.loc.line >= 6 && d.loc.line <= 7)
        << d.loc.line << ": " << d.message;
  }
}

TEST(ArrayMethodValidation, AClassTypedefDimensionMakesItAssociative) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  class C; typedef int J; typedef int K; int m[K]; int f[4]; endclass\n"
      "  class D extends C; int d[K]; endclass\n"
      "  C c = new; D h = new; int n;\n"
      "  initial begin\n"
      "    n = c.m.num();\n"
      "    n = h.m.num();\n"
      "    n = h.d.num();\n"
      "    n = c.f.num();\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(
      diags, "'num' is not a built-in method of the fixed-size array 'c.f'", 9,
      "7.12"));
  for (const auto& d : diags) {
    EXPECT_FALSE(d.loc.line >= 6 && d.loc.line <= 8)
        << d.loc.line << ": " << d.message;
  }
}

TEST(ArrayMethodValidation, AScopeNamedConstantDimensionIsFixedSize) {
  ElabFixture f;
  ElaborateSrc(
      "package p; parameter int N = 3; endpackage\n"
      "class C; localparam int K = 3; typedef int T; endclass\n"
      "module top;\n"
      "  class H; int a [p::N]; int b [C::K]; int c [C::T]; endclass\n"
      "  int a [p::N];\n"
      "  int b [C::K];\n"
      "  int c [C::T];\n"
      "  H h = new;\n"
      "  int n;\n"
      "  initial begin\n"
      "    n = a.num();\n"
      "    n = b.num();\n"
      "    n = c.num();\n"
      "    n = h.a.num();\n"
      "    n = h.b.num();\n"
      "    n = h.c.num();\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  constexpr struct {
    int line;
    const char* named;
  } kFixed[] = {{11, "a"}, {12, "b"}, {14, "h.a"}, {15, "h.b"}};
  for (const auto& fixed : kFixed) {
    EXPECT_TRUE(ReportedError(
        diags,
        std::format("'num' is not a built-in method of the fixed-size array "
                    "'{}'",
                    fixed.named),
        fixed.line, "7.12"))
        << fixed.named;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 4u) << ErrorsOf(diags);
}

TEST(ArrayMethodValidation, ReceiversNotOneMemberOfAVariablePassClean) {
  ElabFixture f;
  ElaborateSrc(
      "package p; int q[$]; endpackage\n"
      "module child; int q[$]; endmodule\n"
      "module top;\n"
      "  typedef struct { int q[$]; } in_t;\n"
      "  typedef struct { in_t in; string str; } out_t;\n"
      "  out_t ss; int ar[2][$]; int n;\n"
      "  child u();\n"
      "  initial begin\n"
      "    ss.in.q.delete();\n"
      "    p::q.delete();\n"
      "    ar[0].delete();\n"
      "    u.q.delete();\n"
      "    n = ss.str.len();\n"
      "  end\n"
      "endmodule\n",
      f, "top");
  for (const auto& d : f.diag.Diagnostics()) {
    EXPECT_FALSE(d.loc.line >= 9 && d.loc.line <= 13)
        << d.loc.line << ": " << d.message;
  }
}

TEST(ArrayMethodValidation, MissingWithClauseReportedAtElaboration) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int q[$] = '{1, 2, 3};\n"
      "  int r[$];\n"
      "  bit go = 0;\n"
      "  initial if (go) begin\n"
      "    r = q.find(x);\n"
      "    r = q.find_index;\n"
      "    r = q.map();\n"
      "    q.sort(x);\n"
      "    r = q.find with (item > 1);\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags, "iterator argument without 'with' clause", 6,
                            "7.12"));
  EXPECT_TRUE(ReportedError(
      diags, "array locator method 'find_index' requires a 'with' clause", 7,
      "7.12.1"));
  EXPECT_TRUE(ReportedError(
      diags, "array method 'map' requires a 'with' clause", 8, "7.12.5"));
  EXPECT_TRUE(ReportedError(diags, "iterator argument without 'with' clause", 9,
                            "7.12"));
  for (const auto& d : diags) EXPECT_NE(d.loc.line, 10u) << d.message;
}

TEST(ArrayMethodElaboration,
     IteratorArgumentWithoutWithReportedForEveryMethodKind) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int a [3]; int b []; int s;\n"
      "  initial begin\n"
      "    s = a.sum(x);\n"
      "    b = a.map(z);\n"
      "    a.sort(w);\n"
      "    s = a.sum(v) with (v + 1);\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (uint32_t line : {4u, 5u, 6u}) {
    EXPECT_TRUE(ReportedError(diags, "iterator argument without 'with' clause",
                              line, "7.12"))
        << line;
  }
  EXPECT_FALSE(ReportedError(diags, "iterator argument without 'with' clause",
                             7, "7.12"));
}

TEST(ArrayMethodElaboration,
     IteratorArgumentWithoutWithReportedInSubroutinesAndMethods) {
  ElabFixture f;
  ElaborateSrc(
      "class K;\n"
      "  int a [3];\n"
      "  function int f(); return a.sum(x); endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int a [3];\n"
      "  function int g(); return a.product(y); endfunction\n"
      "  task tk; a.sort(w); endtask\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (uint32_t line : {3u, 7u, 8u}) {
    EXPECT_TRUE(ReportedError(diags, "iterator argument without 'with' clause",
                              line, "7.12"))
        << line;
  }
}

struct ShadowedArray {
  const char* declaration;
  std::string_view kind;
  std::string_view subclause;
};

constexpr ShadowedArray kShadowedArrays[] = {
    {.declaration = "int m [2];",
     .kind = "fixed-size array",
     .subclause = "7.12"},
    {.declaration = "int m [];", .kind = "dynamic array", .subclause = "7.5"},
    {.declaration = "int m [$];", .kind = "queue", .subclause = "7.10.2"},
    {.declaration = "int m [string];",
     .kind = "associative array",
     .subclause = "7.9"}};

std::string InAModule(std::string_view array, std::string_view procedure) {
  return "class M;\n  function void show(); endfunction\nendclass\n"
         "module top;\n  " +
         std::string(array) + "\n  " + std::string(procedure) + "\nendmodule\n";
}

TEST(ArrayMethodValidation, ABlocksOwnHandleIsNotTheModulesArray) {
  constexpr const char* kProcedures[] = {
      "initial begin automatic M m = new; m.show(); end",
      "initial fork automatic M m = new; m.show(); join",
      "initial begin automatic M m = new; begin m.show(); end end",
      "initial begin begin automatic M m = new; m.show(); end end"};
  for (const ShadowedArray& array : kShadowedArrays) {
    for (const char* procedure : kProcedures) {
      const std::string kSource = InAModule(array.declaration, procedure);
      EXPECT_TRUE(ElabOk(kSource)) << kSource;
    }
  }
}

TEST(ArrayMethodValidation, AfterABlockEndsItsNameIsTheModulesArrayAgain) {
  for (const ShadowedArray& array : kShadowedArrays) {
    const std::string kSource = InAModule(
        array.declaration,
        "initial begin\n    begin automatic M m = new; m.show(); end\n"
        "    m.show();\n  end");
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "'show' is not a built-in method of the " +
                                  std::string(array.kind) + " 'm'",
                              8, array.subclause))
        << kSource;
  }
}

TEST(ArrayMethodValidation, ABlocksOwnArrayIsJudgedByItsOwnKind) {
  EXPECT_TRUE(ElabOk(InAModule(
      "int m [2];", "initial begin automatic int m [$]; m.push_back(1); end")));
  ElabFixture f;
  ElaborateSrc(InAModule("int m [string];",
                         "initial begin automatic string s; automatic int m "
                         "[int]; void'(m.first(s)); end"),
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "traversal method 'first' argument is not "
                            "assignment compatible with the index type",
                            6, "7.9.8"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

struct ReturnedArray {
  std::string_view type;
  std::string_view dims;
  std::string_view kind;
  std::string_view having;
};

constexpr ReturnedArray kReturnedArrays[] = {
    {.type = "int", .dims = "[$]", .kind = "queue", .having = "size()"},
    {.type = "int", .dims = "[]", .kind = "dynamic array", .having = "size()"},
    {.type = "int",
     .dims = "[int]",
     .kind = "associative array",
     .having = "exists(1)"},
    {.type = "int",
     .dims = "[2]",
     .kind = "fixed-size array",
     .having = "sum()"}};

struct ReturnPlace {
  const char* where;
  std::string_view before;
  std::string_view between;
  std::string_view callee;
  std::string_view after;
};

constexpr ReturnPlace kReturnPlaces[] = {
    {.where = "module",
     .before = "module t;\n",
     .between = "  initial $display(\"%0d\", ",
     .callee = "f()",
     .after = ");\nendmodule\n"},
    {.where = "interface",
     .before = "interface i;\n",
     .between = "  initial $display(\"%0d\", ",
     .callee = "f()",
     .after = ");\nendinterface\nmodule t; i u(); endmodule\n"},
    {.where = "program",
     .before = "program t;\n",
     .between = "  initial $display(\"%0d\", ",
     .callee = "f()",
     .after = ");\nendprogram\n"},
    {.where = "checker",
     .before = "checker c;\n",
     .between = "  final $display(\"%0d\", ",
     .callee = "f()",
     .after = ");\nendchecker\nmodule t; c k(); endmodule\n"},
    {.where = "generate block",
     .before = "module t;\n  if (1) begin : g\n",
     .between = "  initial $display(\"%0d\", ",
     .callee = "f()",
     .after = ");\n  end\nendmodule\n"},
    {.where = "package, by its scoped name",
     .before = "package p;\n",
     .between = "endpackage\nmodule t;\n  initial $display(\"%0d\", ",
     .callee = "p::f()",
     .after = ");\nendmodule\n"},
    {.where = "package, imported",
     .before = "package p;\n",
     .between = "endpackage\nmodule t;\n  import p::*;\n"
                "  initial $display(\"%0d\", ",
     .callee = "f()",
     .after = ");\nendmodule\n"},
    {.where = "compilation unit",
     .before = "",
     .between = "module t;\n  initial $display(\"%0d\", ",
     .callee = "f()",
     .after = ");\nendmodule\n"},
    {.where = "compilation unit, through $unit",
     .before = "",
     .between = "module t;\n  initial $display(\"%0d\", ",
     .callee = "$unit::f()",
     .after = ");\nendmodule\n"},
    {.where = "class, through a handle",
     .before = "class C;\n",
     .between = "endclass\nmodule t;\n  C h = new;\n"
                "  initial $display(\"%0d\", ",
     .callee = "h.f()",
     .after = ");\nendmodule\n"},
    {.where = "class, by its bare name in another method",
     .before = "class C;\n",
     .between = "  function void show(); $display(\"%0d\", ",
     .callee = "f()",
     .after = "); endfunction\nendclass\nmodule t;\n  C h = new;\n"
              "  initial h.show();\nendmodule\n"},
    {.where = "instance, by a hierarchical name",
     .before = "module m;\n",
     .between = "endmodule\nmodule t;\n  m u();\n  initial $display(\"%0d\", ",
     .callee = "u.f()",
     .after = ");\nendmodule\n"}};

std::string CallOnAReturnedArray(const ReturnPlace& place,
                                 std::string_view declared,
                                 std::string_view method) {
  return std::string(place.before) + std::string(declared) +
         std::string(place.between) + std::string(place.callee) + "." +
         std::string(method) + std::string(place.after);
}

std::string FunctionReturning(const ReturnedArray& array) {
  return "  typedef " + std::string(array.type) + " r_t " +
         std::string(array.dims) +
         ";\n  function automatic r_t f(); r_t r; return r; endfunction\n";
}

TEST(ReturnedArrayMethods, AMethodOfAReturnedArrayIsJudgedInEveryPlace) {
  for (const ReturnPlace& place : kReturnPlaces) {
    for (const ReturnedArray& array : kReturnedArrays) {
      const std::string kDeclared = FunctionReturning(array);
      EXPECT_TRUE(ElabOk(CallOnAReturnedArray(place, kDeclared, array.having)))
          << place.where << ", " << array.kind;
      ElabFixture f;
      const std::string kSource =
          CallOnAReturnedArray(place, kDeclared, "find()");
      ElaborateSrc(kSource, f);
      const std::string kBefore =
          kSource.substr(0, kSource.find(std::string(place.callee) + "."));
      const auto kLine = static_cast<std::uint32_t>(
          1 + std::count(kBefore.begin(), kBefore.end(), '\n'));
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                                "array locator method 'find' requires a "
                                "'with' clause",
                                kLine, "7.12.1"))
          << place.where << ", " << array.kind;
    }
  }
}

TEST(ArrayMethodElaboration,
     IteratorArgumentWithoutWithIsReportedInEveryPlace) {
  constexpr std::string_view kMessage =
      "iterator argument without 'with' clause";
  for (std::string_view statement :
       {"void'({A}.sum(x));", "void'({A}.find(x));", "{A}.sort(x);"}) {
    ExpectReportedInEveryPlace({.declared = "int a [3];",
                                .statement = statement,
                                .message = kMessage,
                                .subclause = "7.12"});
  }
}

TEST(ArrayMethodElaboration, IteratorArgumentWithAWithIsAcceptedInEveryPlace) {
  for (std::string_view statement :
       {"void'({A}.sum(x) with (x + 1));", "void'({A}.find(x) with (x > 1));",
        "{A}.sort(x) with (-x);"}) {
    ExpectAcceptedInEveryPlace("int a [3];", statement);
  }
}

constexpr const char* kReturnTypeSpellings[] = {
    "package p; typedef int r_t[$]; endpackage\nmodule t;\n"
    "  function automatic p::r_t f(); p::r_t r; return r; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n",
    "package p; typedef int r_t[$]; endpackage\n"
    "module t #(type T = p::r_t);\n"
    "  function automatic T f(); T r; return r; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n",
    "module t;\n  int q[$];\n"
    "  function automatic type(q) f(); return q; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n",
    "typedef int r_t[$]; r_t q;\nmodule t;\n"
    "  function automatic type($unit::q) f(); return $unit::q; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n",
    "module t;\n  typedef int r_t[$];\n"
    "  function automatic type(r_t) f(); r_t r; return r; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n",
    "module t;\n  typedef struct {int q[$];} s_t;\n"
    "  function automatic s_t f(); s_t r; return r; endfunction\n"
    "  initial void'(f().q.{M});\nendmodule\n",
    "class C; typedef int r_t[$];\n"
    "  static function r_t f(); r_t r; return r; endfunction\nendclass\n"
    "module t; initial void'(C::f().{M}); endmodule\n",
    "module t;\n  int q[2][$];\n"
    "  function automatic type(q[0]) f(); return q[0]; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n",
    "module t;\n  struct {int q[$];} s;\n"
    "  function automatic type(s.q) f(); return s.q; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n",
    "package p; int q[$]; endpackage\nmodule t;\n"
    "  function automatic type(p::q) f(); return p::q; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n",
    "module t; typedef int r_t[$];\n"
    "  function automatic r_t g(); r_t r; return r; endfunction\n"
    "  function automatic type(g()) f(); r_t r; return r; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n",
    "typedef int r_t[$];\n"
    "function automatic r_t g(); r_t r; return r; endfunction\n"
    "module t; function automatic type($unit::g()) f(); return g(); "
    "endfunction\n  initial void'(f().{M});\nendmodule\n",
    "package p; typedef int r_t[$];\n"
    "function automatic r_t g(); r_t r; return r; endfunction endpackage\n"
    "module t; function automatic type(p::g()) f(); return p::g(); "
    "endfunction\n  initial void'(f().{M});\nendmodule\n",
    "module t; typedef struct {int q[$];} s_t;\n"
    "  function automatic s_t g(); s_t r; return r; endfunction\n"
    "  function automatic type(g().q) f(); return g().q; endfunction\n"
    "  initial void'(f().{M});\nendmodule\n"};

TEST(ReturnedArrayMethods, TheReturnTypesSpellingDoesNotHideTheArray) {
  for (const char* spelling : kReturnTypeSpellings) {
    EXPECT_TRUE(ElabOk(EveryMarkReplaced(spelling, "{M}", "size()")))
        << spelling;
    ElabFixture f;
    ElaborateSrc(EveryMarkReplaced(spelling, "{M}", "find()"), f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "array locator method 'find' requires a 'with' "
                              "clause",
                              4, "7.12.1"))
        << spelling;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << spelling;
  }
}

struct ReturnedCondition {
  std::string_view element;
  std::string_view wrong;
  std::string_view allowed_element;
  std::string_view allowed;
  std::string_view message;
  std::string_view subclause;
};

constexpr ReturnedCondition kReturnedConditions[] = {
    {.element = "int",
     .wrong = "void'(f().map());",
     .allowed_element = "int",
     .allowed = "void'(f().map() with (item + 1));",
     .message = "array method 'map' requires a 'with' clause",
     .subclause = "7.12.5"},
    {.element = "int",
     .wrong = "void'(f().find());",
     .allowed_element = "int",
     .allowed = "void'(f().find() with (item > 1));",
     .message = "array locator method 'find' requires a 'with' clause",
     .subclause = "7.12.1"},
    {.element = "int",
     .wrong = "void'(f().sum(x));",
     .allowed_element = "int",
     .allowed = "void'(f().sum(x) with (x + 1));",
     .message = "iterator argument without 'with' clause",
     .subclause = "7.12"},
    {.element = "string",
     .wrong = "void'(f().sum());",
     .allowed_element = "int",
     .allowed = "void'(f().sum());",
     .message = "reduces values of a type its operation is not defined for",
     .subclause = "7.12.3"},
    {.element = "K",
     .wrong = "void'(f().min());",
     .allowed_element = "int",
     .allowed = "void'(f().min());",
     .message = "compares values of a type without relational operators",
     .subclause = "7.12.1"},
    {.element = "K",
     .wrong = "f().sort();",
     .allowed_element = "int",
     .allowed = "f().sort();",
     .message = "compares values of a type without relational operators",
     .subclause = "7.12.2"}};

std::string ReturnedQueueOf(std::string_view element,
                            std::string_view statement) {
  return "class K; endclass\nmodule t;\n  typedef " + std::string(element) +
         " r_t[$];\n"
         "  function automatic r_t f(); r_t r; return r; endfunction\n"
         "  initial " +
         std::string(statement) + "\nendmodule\n";
}

TEST(ReturnedArrayMethods, EachConditionOfAMethodHoldsOnAReturnedArray) {
  for (const ReturnedCondition& condition : kReturnedConditions) {
    EXPECT_TRUE(
        ElabOk(ReturnedQueueOf(condition.allowed_element, condition.allowed)))
        << condition.allowed;
    ElabFixture f;
    ElaborateSrc(ReturnedQueueOf(condition.element, condition.wrong), f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), condition.message, 5,
                              condition.subclause))
        << condition.wrong;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << condition.wrong;
  }
}

struct MethodsOfAKind {
  std::string_view dims;
  std::string_view kind;
  std::vector<std::string_view> having;
};

const std::vector<MethodsOfAKind>& MethodsOfEachKind() {
  static const std::vector<MethodsOfAKind> kMethods = {
      {.dims = "[$]",
       .kind = "queue",
       .having = {"size()", "pop_front()", "push_back(1)", "insert(0, 1)",
                  "delete()", "sum()"}},
      {.dims = "[]",
       .kind = "dynamic array",
       .having = {"size()", "delete()", "sum()"}},
      {.dims = "[int]",
       .kind = "associative array",
       .having = {"exists(1)", "first(k)", "num()", "size()", "delete()",
                  "sum()"}},
      {.dims = "[2]",
       .kind = "fixed-size array",
       .having = {"sum()", "min()"}}};
  return kMethods;
}

std::string StatementOnAReturned(std::string_view dims,
                                 std::string_view method) {
  return "module t;\n  int k;\n  typedef int r_t " + std::string(dims) +
         ";\n  function automatic r_t f(); r_t r; return r; endfunction\n"
         "  initial f()." +
         std::string(method) + ";\nendmodule\n";
}

TEST(ReturnedArrayMethods, EachKindsMethodsAreAcceptedOnAReturnedArray) {
  for (const MethodsOfAKind& kind : MethodsOfEachKind()) {
    for (std::string_view method : kind.having) {
      EXPECT_TRUE(ElabOk(StatementOnAReturned(kind.dims, method)))
          << kind.kind << ", " << method;
    }
  }
}

constexpr const char* kClassNamedTypes[] = {
    "class C #(type T = int);\n  T q[$];\n  function void f();\n"
    "    void'(q.{M});\n  endfunction\nendclass\nmodule t; C c; endmodule\n",
    "class C #(type T = int);\n  T q[$];\nendclass\n"
    "module t; C c; initial void'(c.q.{M}); endmodule\n",
    "class B #(type T = int); T q[$]; endclass\n"
    "class D extends B #(string);\nendclass\n"
    "module t; D c; initial void'(c.q.{M}); endmodule\n",
    "module m #(type T = int);\n  class C; T q[$];\n  function void f();\n"
    "    void'(q.{M});\n  endfunction\n  endclass\nendmodule\n"
    "module t; m u(); endmodule\n",
    "class C; typedef int a_t[$]; typedef a_t b_t;\n  b_t q;\n"
    "  function void f();\n    void'(q.{M});\n  endfunction\nendclass\n"
    "module t; C c; endmodule\n",
    "typedef int q_t[$];\nclass C; typedef q_t own_t; own_t q;\nendclass\n"
    "module t; C c; initial void'(c.q.{M}); endmodule\n",
    "class C; class N; endclass\n  N q[$];\n  function void f();\n"
    "    void'(q.{M});\n  endfunction\nendclass\nmodule t; C c; endmodule\n",
    "class C; int q[$];\n\n  function void f();\n"
    "    void'(this.q.{M});\n  endfunction\nendclass\n"
    "module t; C c; endmodule\n",
    "typedef int b_t[$];\nclass C; typedef b_t a_t; typedef a_t b_t; a_t q;\n"
    "  function void f();\n    void'(q.{M});\n  endfunction\nendclass\n"
    "module t; C c; endmodule\n",
    "class B; typedef int b_t[$]; typedef b_t a_t; endclass\n"
    "class C extends B; typedef string b_t; a_t q;\n"
    "  function void f();\n    void'(q.{M});\n  endfunction\nendclass\n"
    "module t; C c; endmodule\n"};

TEST(ArrayMethodValidation, ATypeTheClassNamesDoesNotHideTheArray) {
  for (const char* named : kClassNamedTypes) {
    EXPECT_TRUE(ElabOk(EveryMarkReplaced(named, "{M}", "find() with (1)")))
        << named;
    ElabFixture f;
    ElaborateSrc(EveryMarkReplaced(named, "{M}", "find()"), f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "array locator method 'find' requires a 'with' "
                              "clause",
                              4, "7.12.1"))
        << named;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << named;
  }
}

TEST(ArrayMethodValidation, AnElementOfAnUnboundTypeParameterIsNotJudged) {
  for (const char* source :
       {"class T; endclass\n"
        "class C #(type T = int); T q[$];\n"
        "  function void f(); q.sort(); endfunction\n"
        "endclass\nmodule t; C c; endmodule\n",
        "class C #(type T = int); int a[T]; T k;\n"
        "  function int f(); return a.first(k); endfunction\n"
        "endclass\nmodule t; C c; endmodule\n",
        "class C #(type T = int); int a[int]; T k;\n"
        "  function int f(); return a.first(k); endfunction\n"
        "endclass\nmodule t; C c; endmodule\n",
        "class C #(type T = int); int q[$];\n"
        "  function int f(); return q.sum() with (T'(item)); endfunction\n"
        "endclass\nmodule t; C c; endmodule\n"}) {
    EXPECT_TRUE(ElabOk(source)) << source;
  }
}

TEST(ArrayMethodValidation, AnUnboundTypeParameterLeavesTheArraysOwnKind) {
  ElabFixture f;
  ElaborateSrc(
      "module m #(parameter type T);\n"
      "  T q[$];\n"
      "  initial void'(q.find());\n"
      "endmodule\n"
      "module t; m u(); endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "type parameter 'T' of 'm' has no default type", 5,
                            "6.20.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array locator method 'find' requires a 'with' "
                            "clause",
                            3, "7.12.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ArrayMethodElaboration, ASliceAndARowsIndexAreAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int q[$];\n"
             "  int m[4][4];\n"
             "  int r[$][4];\n"
             "  int s;\n"
             "  initial begin\n"
             "    s = q[0:1].sum();\n"
             "    r = m.find(row) with (row.index == 2);\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ReturnedArrayMethods, ACallThroughAMissingModuleIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  missing m();\n"
      "  int s;\n"
      "  initial s = m.f().size();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "unknown module 'missing'", 2,
                            "23.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ReturnedArrayMethods, ATypeReferenceToAnExpressionReturnsNoArray) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int n;\n"
      "  function automatic type(n + 1) f(); return n; endfunction\n"
      "  initial n = f().size();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'size' is not a built-in method of the integral "
                            "or real value that 'f()' returns",
                            4, "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ReturnedArrayMethods, AReturnedStringKeepsItsOwnMethods) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  typedef struct {string s;} y_t;\n"
             "  typedef struct {y_t y;} x_t;\n"
             "  static function x_t g(); x_t r; return r; endfunction\n"
             "endclass\n"
             "module t;\n"
             "  int n;\n"
             "  function automatic type(C::g().y.s) f(); return \"abc\"; "
             "endfunction\n"
             "  initial n = f().len();\n"
             "endmodule\n"));
}

TEST(ReturnedArrayMethods, ATypeReferenceToItsOwnFunctionEnds) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  function automatic type(p::f()) f(); return 1; endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  int n;\n"
      "  initial n = p::f().sum(i);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to unresolved identifier 'i'", 6,
                            "23.9"));
}

TEST(ReturnedArrayMethods, AnArgumentListAfterASelectReturnsNothing) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "module t;\n"
      "  int a[2];\n"
      "  int n;\n"
      "  initial n = a[0]().size();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an argument list follows the name of a subroutine "
                            "or a method, not a call or a select",
                            4, "A.8.2"));
}

constexpr const char* kCallsAroundAnIteratorArgument[] = {
    "package p; int q[$]; endpackage\nmodule t;\n  int r[$], i, n;\n"
    "  initial n = p::q.other(r.sum(i));\nendmodule\n",
    "int q[$];\nmodule t;\n  int r[$], i, n;\n"
    "  initial n = $unit::q.other(r.sum(i));\nendmodule\n",
    "module t;\n  int q[$], r[$], i, n;\n  initial begin automatic int q[2];\n"
    "    n = q.other(r.sum(i));\n  end\nendmodule\n",
    "module t; typedef int q_t[$]; typedef struct {q_t f;} s_t;\n  s_t s;\n"
    "  int r[$], i, n;\n  initial n = s.f.other(r.sum(i));\nendmodule\n",
    "module t;\n  struct {int f[$];} s;\n  int r[$], i, n;\n"
    "  initial n = s.f.other(r.sum(i));\nendmodule\n",
    "module t; typedef int q_t[$];\n  q_t q;\n  int r[$], i, n;\n"
    "  initial n = q.other(r.sum(i));\nendmodule\n",
    "package p; typedef int q_t[$]; endpackage\nmodule t; p::q_t q;\n"
    "  int r[$], i, n;\n  initial n = q.other(r.sum(i));\nendmodule\n",
    "typedef int q_t[$]; module t #(type T = q_t);\n  T q;\n"
    "  int r[$], i, n;\n  initial n = q.other(r.sum(i));\nendmodule\n",
    "typedef int q_t[$]; class C; q_t f; endclass\nmodule t; C c;\n"
    "  int r[$], i, n;\n  initial n = c.f.other(r.sum(i));\nendmodule\n"};

TEST(ArrayMethodElaboration, AnIteratorArgumentInsideAnotherCallIsReported) {
  for (const char* source : kCallsAroundAnIteratorArgument) {
    ElabFixture f;
    ElaborateSrc(source, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "iterator argument without 'with' clause", 4,
                              "7.12"))
        << source;
  }
}

struct IteratorNamedAsAVariable {
  std::string_view array;
  std::string_view variable;
  std::string_view used;
  std::string_view message;
  std::string_view subclause;
};

constexpr IteratorNamedAsAVariable kIteratorsNamedAsVariables[] = {
    {"int a[3]", "logic [5:0] {X}", "{X}.index",
     "'index' is not a built-in method of the integral or real value", "23.7"},
    {"int a[3]", "logic {X}", "{X}[0]",
     "bit-select or part-select of a scalar is illegal", "11.5.1"},
    {"int a[3]", "parameter real {X} = 1.5", "{X}[0]",
     "bit-select of a real parameter is illegal", "11.5.1"},
    {"int a[3][2]", "bit {X}[2]", "{X}[1][0]",
     "bit-select or part-select of a scalar is illegal", "11.5.1"},
    {"int a[3]", "real {X}", "{X}[0]",
     "bit-select of a real variable is illegal", "6.12"},
    {"int a[3]", "struct {int f;} {X}", "({X} + 1)",
     "an unpacked structure or union is not an operand of this operator",
     "11.3"},
    {"int a[3]", "int {X}[2]", "({X} + 1)",
     "an unpacked array is not an operand of this operator", "7.4.6"},
    {"logic [7:0] a[3]", "logic [0:7] {X}", "{X}[3:0]",
     "part-select's first index must address a more significant bit than its "
     "second index",
     "11.5.1"}};

struct IteratorCall {
  std::string_view call;
  std::string_view iterator;
};

constexpr IteratorCall kIteratorCalls[] = {
    {"a.sum(x)", "x"}, {"a.sum()", "item"}, {"a.sum", "item"}};

TEST(ArrayMethodElaboration, AnIteratorHidesAVariableOnlyInItsWithExpression) {
  for (const IteratorNamedAsAVariable& named : kIteratorsNamedAsVariables) {
    for (const IteratorCall& written : kIteratorCalls) {
      const std::string kSource = EveryMarkReplaced(
          std::format("module t;\n  {};\n  {};\n  int s;\n"
                      "  initial s = {} with ({}) +\n    {};\nendmodule\n",
                      named.array, named.variable, written.call, named.used,
                      named.used),
          "{X}", written.iterator);
      SCOPED_TRACE(kSource);
      ElabFixture f;
      ElaborateSrc(kSource, f);
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), named.message, 6,
                                named.subclause));
      EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 5));
    }
  }
}

}  // namespace
