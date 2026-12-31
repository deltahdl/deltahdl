#include <gtest/gtest.h>

#include <string>
#include <utility>

#include "fixture_elaborator.h"
#include "helpers_array_method_places.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

TEST(DefaultArgumentElaboration, MissingArgNoDefaultError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  function int add(int a, int b);\n"
      "    return a + b;\n"
      "  endfunction\n"
      "  int x;\n"
      "  initial x = add(1);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "missing argument 'b' in call to 'add'", 6,
                            "13.5.3"));
}

TEST(DefaultArgumentElaboration, MissingArgumentWithNoDefaultNames13_5_3) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  function int add(int a, int b);\n"
      "    return a + b;\n"
      "  endfunction\n"
      "  int x;\n"
      "  initial x = add(1);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "missing argument 'b' in call to 'add'", 6,
                            "13.5.3"));
}

TEST(DefaultArgumentElaboration, MissingArgWithDefaultOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function int inc(int a, int step = 1);\n"
      "    return a + step;\n"
      "  endfunction\n"
      "  int x;\n"
      "  initial x = inc(5);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(DefaultArgumentElaboration, AllDefaultsNoArgsOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function int compute(int a = 1, int b = 2);\n"
      "    return a + b;\n"
      "  endfunction\n"
      "  int x;\n"
      "  initial x = compute();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(DefaultArgumentElaboration, EmptyPlaceholderWithDefaultOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  task read(int j = 0, int k, int data = 1);\n"
      "  endtask\n"
      "  initial read(, 5);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(DefaultArgumentElaboration, EmptyPlaceholderNoDefaultError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task read(int j = 0, int k, int data = 1);\n"
      "  endtask\n"
      "  initial read(1, , 7);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "missing argument 'k' in call to 'read'", 4,
                            "13.5.3"));
}

TEST(DefaultArgumentElaboration, DefaultOnNonAnsiDeclError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  function int foo;\n"
      "    input int x = 5;\n"
      "    foo = x;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "default argument values are only allowed with", 2,
                            "13.5.3"));
}

TEST(DefaultArgumentElaboration, DefaultRefsDeclaringScopeOk) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, w;\n"
      "  task t1(output logic o = a);\n"
      "  endtask\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(DefaultArgumentElaboration, DefaultRefsUndeclaredNameError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic a, w;\n"
      "  task t2(output logic o = b);\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "default value for 'o' references 'b'", 3,
                            "13.5.3"));
}

TEST(DefaultArgumentElaboration, TaggedMemberNameInDefaultIsNoName) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { void Invalid; int Valid; } VInt;\n"
      "  function void h(VInt a, VInt b = tagged Invalid); endfunction\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(DefaultArgumentElaboration, TaggedMemberValueInDefaultIsResolved) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { void Invalid; int Valid; } VInt;\n"
      "  function void h(VInt b = tagged Valid k); endfunction\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "default value for 'b' references 'k' which is not "
                            "declared in the subroutine's declaring scope",
                            3, "13.5.3"));
}

TEST(DefaultArgumentElaboration,
     DefaultOnANonAnsiTaskIsReportedBesideAnAnsiOne) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task t;\n"
      "    input int x = 5;\n"
      "  endtask\n"
      "  task u(input int x = 5);\n"
      "  endtask\n"
      "  task v;\n"
      "    input int x;\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "default argument values are only allowed with", 2,
                            "13.5.3"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 5));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 7));
}

TEST(DefaultArgumentElaboration,
     DISABLED_APositionalScopedCallOmittingAFormalWithoutADefault) {
  const std::string kSrc =
      "package q;\n"
      "  function automatic int get(int k, int d = 1); return k; endfunction\n"
      "endpackage\n"
      "interface bus;\n"
      "  function automatic int get(int k, int d = 1); return k; endfunction\n"
      "endinterface\n"
      "class K;\n"
      "  function int get(int k, int d = 1); return k; endfunction\n"
      "  static function int sget(int k, int d = 1); return k; endfunction\n"
      "  task put(int k, int d = 1); endtask\n"
      "endclass\n"
      "module m;\n"
      "  K h = new();\n"
      "  bus b();\n"
      "  int y;\n"
      "  initial begin\n"
      "    y = h.get();\n"
      "    y = h.get(, 3);\n"
      "    y = K::sget();\n"
      "    h.put();\n"
      "    y = q::get();\n"
      "    y = b.get();\n"
      "    y = h.get(2) + q::get(2) + b.get(2);\n"
      "  end\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  for (const auto& [kText, kCallee] :
       {std::pair<const char*, const char*>{"h.get();", "get"},
        {"h.get(, 3);", "get"},
        {"K::sget();", "sget"},
        {"h.put();", "put"},
        {"q::get();", "get"},
        {"b.get();", "get"}}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::string("missing argument 'k' in call to '") + kCallee + "'",
        LineHolding(kSrc, kText), "13.5.3"))
        << kText;
  }
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(),
                           LineHolding(kSrc, "h.get(2) + q::get(2)")));
}

constexpr ArrayMethodCase kBuiltInCallsLackingAnArgument[] = {
    {.declared = "int a [int];",
     .statement = "void'({A}.exists());",
     .message = "missing argument 'index' in call to 'exists'",
     .subclause = "13.5.3"},
    {.declared = "int a [int];",
     .statement = "void'({A}.first());",
     .message = "missing argument 'index' in call to 'first'",
     .subclause = "13.5.3"},
    {.declared = "int a [int];",
     .statement = "k = {A}.last;",
     .message = "missing argument 'index' in call to 'last'",
     .subclause = "13.5.3"},
    {.declared = "int a [int];",
     .statement = "void'({A}.next());",
     .message = "missing argument 'index' in call to 'next'",
     .subclause = "13.5.3"},
    {.declared = "int a [int];",
     .statement = "k = {A}.prev;",
     .message = "missing argument 'index' in call to 'prev'",
     .subclause = "13.5.3"},
    {.declared = "int a [$];",
     .statement = "{A}.insert(0);",
     .message = "missing argument 'item' in call to 'insert'",
     .subclause = "13.5.3"},
    {.declared = "int a [$];",
     .statement = "{A}.insert(, 5);",
     .message = "missing argument 'index' in call to 'insert'",
     .subclause = "13.5.3"},
    {.declared = "int a [$];",
     .statement = "{A}.push_back();",
     .message = "missing argument 'item' in call to 'push_back'",
     .subclause = "13.5.3"},
    {.declared = "int a [$];",
     .statement = "{A}.push_front();",
     .message = "missing argument 'item' in call to 'push_front'",
     .subclause = "13.5.3"}};

TEST(DefaultArgumentElaboration,
     ABuiltInArrayMethodLackingAnArgumentIsReportedInEveryPlace) {
  for (const ArrayMethodCase& wrong : kBuiltInCallsLackingAnArgument) {
    ExpectReportedInEveryPlace(wrong);
  }
}

constexpr ArrayMethodCase kBuiltInCallsNamingAnEmptyArgument[] = {
    {.declared = "int a [int];",
     .statement = "void'({A}.exists(.index()));",
     .message = "missing argument 'index' in call to 'exists'",
     .subclause = "13.5.3"},
    {.declared = "int a [$];",
     .statement = "{A}.insert(.index(), .item(3));",
     .message = "missing argument 'index' in call to 'insert'",
     .subclause = "13.5.3"},
    {.declared = "int a [$];",
     .statement = "{A}.insert(.index(0), .item());",
     .message = "missing argument 'item' in call to 'insert'",
     .subclause = "13.5.3"},
    {.declared = "int a [$];",
     .statement = "{A}.insert(0, .item());",
     .message = "missing argument 'item' in call to 'insert'",
     .subclause = "13.5.3"}};

TEST(DefaultArgumentElaboration,
     ABuiltInArrayMethodsNamedAndEmptyArgumentIsReportedInEveryPlace) {
  for (const ArrayMethodCase& wrong : kBuiltInCallsNamingAnEmptyArgument) {
    ExpectReportedInEveryPlace(wrong);
  }
}

TEST(DefaultArgumentElaboration,
     ABuiltInArrayMethodGivenItsArgumentsIsAcceptedInEveryPlace) {
  for (const char* statement :
       {"void'({A}.exists(1));", "void'({A}.exists(.index(1)));",
        "void'({A}.first(k));", "void'({A}.last(k));", "void'({A}.next(k));",
        "void'({A}.prev(k));", "{A}.delete();", "{A}.delete(1);"}) {
    ExpectAcceptedInEveryPlace("int a [int];", statement);
  }
  for (const char* statement :
       {"{A}.insert(0, 5);", "{A}.insert(.item(5), .index(0));",
        "{A}.push_back(1);", "{A}.push_front(.item(1));", "{A}.delete();",
        "{A}.delete(0);"}) {
    ExpectAcceptedInEveryPlace("int a [$];", statement);
  }
}

TEST(DefaultArgumentElaboration, InsertLackingBothArgumentsReportsEach) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  initial q.insert();\n"
      "endmodule\n",
      f);
  for (const char* message : {"missing argument 'index' in call to 'insert'",
                              "missing argument 'item' in call to 'insert'"}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 3, "13.5.3"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(DefaultArgumentElaboration,
     AnEmptyArgumentOfAConstantCallTakesItsDefault) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package pk;\n"
      "  function automatic int f(int a = 1, int b = 2);\n"
      "    return a * 10 + b;\n"
      "  endfunction\n"
      "endpackage\n"
      "module m;\n"
      "  function automatic int f(int a = 1, int b = 2);\n"
      "    return a * 10 + b;\n"
      "  endfunction\n"
      "  localparam int P = f(, 5);\n"
      "  localparam int Q = f(4, );\n"
      "  localparam int R = f(, );\n"
      "  localparam int K = pk::f(, 7);\n"
      "  logic [f(, 5)-1:0] v;\n"
      "  if (f(, 5) == 15) begin : g\n"
      "    localparam int G = 1;\n"
      "  end else begin : h\n"
      "    localparam int H = 2;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "P"), 15);
  EXPECT_EQ(ParamValue(design, "Q"), 42);
  EXPECT_EQ(ParamValue(design, "R"), 12);
  EXPECT_EQ(ParamValue(design, "K"), 17);
  const auto* v = FindVar(design, "m", "v");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->width, 15u);
  EXPECT_EQ(ParamValue(design, "G"), 1);
  EXPECT_TRUE(ParamUnresolved(design, "H"));
}

TEST(DefaultArgumentElaboration, ADefaultReadsCallArgumentsAndTypeReferences) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  function int f(int a = $clog2(v), bit b = type(v) == type(int));\n"
      "    return a + b;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(DefaultArgumentElaboration, TheEmptyEscapedNameIsLookedUpAsAnyOther) {
  ElabFixture declared;
  ElaborateSrc(
      "module t;\n"
      "  int \\ ;\n"
      "  function void f(int a = \\ , int b = $clog2(nosuch));\n"
      "  endfunction\n"
      "endmodule\n",
      declared);
  EXPECT_TRUE(ReportedError(declared.diag.Diagnostics(),
                            "default value for 'b' references 'nosuch' which "
                            "is not declared in the subroutine's declaring "
                            "scope",
                            3, "13.5.3"));
  ElabFixture missing;
  ElaborateSrc(
      "module t;\n"
      "  function void f(int a = \\ );\n"
      "  endfunction\n"
      "endmodule\n",
      missing);
  EXPECT_TRUE(ReportedError(missing.diag.Diagnostics(),
                            "default value for 'a' references '' which is not "
                            "declared in the subroutine's declaring scope",
                            2, "13.5.3"));
}

TEST(DefaultArgumentElaboration, AnOmittedArgumentInTheSizeOfACastIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  function automatic int twice(int a);\n"
      "    return 2 * a;\n"
      "  endfunction\n"
      "  logic [7:0] v, w;\n"
      "  initial v = (twice())'(w);\n"
      "endmodule\n",
      f, "t");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "missing argument 'a' in call to 'twice'", 6,
                            "13.5.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
}

}  // namespace
