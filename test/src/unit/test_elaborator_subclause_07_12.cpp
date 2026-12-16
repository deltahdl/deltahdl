#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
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

}  // namespace
