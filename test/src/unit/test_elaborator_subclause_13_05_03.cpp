#include <gtest/gtest.h>

#include <string>
#include <utility>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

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

}  // namespace
