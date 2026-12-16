#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_constraint_item_places.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ConstraintElaboration, ClassWithConstraintDeclaration) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int x;\n"
             "  constraint c { x > 0; }\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(ConstraintElaboration, ClassWithStaticConstraint) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int x;\n"
             "  static constraint c { x > 0; }\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(ConstraintElaboration, ClassWithMultipleConstraints) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int x, y;\n"
             "  constraint c1 { x > 0; }\n"
             "  constraint c2 { y > 0; }\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(ConstraintElaboration, ClassWithConstraintPrototype) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int x;\n"
             "  constraint c;\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(ConstraintElaboration, ClassWithExternConstraintPrototype) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  rand int x;\n"
      "  extern constraint c;\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "explicit constraint prototype 'c' in class 'C' "
                            "has no external constraint block",
                            3, "18.5.1"));
}

TEST(ConstraintElaboration, ClassWithPureConstraintPrototype) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  rand int x;\n"
      "  pure constraint c;\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "pure constraint 'c' needs an abstract class, and "
                            "class 'C' is not declared virtual",
                            3, "18.5.2"));
}

TEST(ConstraintElaboration, ConstraintWithDynamicOverride) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int x;\n"
             "  constraint :initial c { x > 0; }\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(ConstraintElaboration, ExternConstraintDeclaration) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int x;\n"
             "  extern constraint c;\n"
             "endclass\n"
             "constraint C::c { x > 0; }\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(ConstraintElaboration, ConstraintWithComplexBlock) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int a, b, c;\n"
             "  constraint order_c {\n"
             "    solve a before b;\n"
             "    a > 0;\n"
             "    soft b == 1;\n"
             "    if (a > 5) { b < 10; }\n"
             "    foreach (c[i]) c[i] > 0;\n"
             "    unique { a, b };\n"
             "    disable soft a;\n"
             "  }\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

constexpr const char* kNoArrayMethod =
    "'()' follows a constraint_primary that is no array built-in method";

TEST(ConstraintElaboration, ParenthesesOnANonArrayMethodPrimaryAreErrors) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  rand int x, y;\n"
      "  rand int a [];\n"
      "  string s;\n"
      "  function int f(); return 1; endfunction\n"
      "  static function int g(); return 1; endfunction\n"
      "  constraint c1 { disable soft randomize(); }\n"
      "  constraint c2 { solve f() before x; }\n"
      "  constraint c3 { solve x before C::g(); }\n"
      "  constraint c4 { disable soft a.foo(); }\n"
      "  constraint c5 { solve x.size() before y; }\n"
      "  constraint c6 { if (x > 0) { disable soft s.len(); } }\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 7, "A.1.10"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 8, "A.1.10"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 9, "A.1.10"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 10, "A.1.10"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 11, "A.1.10"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 12, "A.1.10"));
}

TEST(ConstraintElaboration, ParenthesesOnAnArrayMethodPrimaryAreAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int arr_t [];\n"
      "class D;\n"
      "  rand int q [$];\n"
      "endclass\n"
      "class C;\n"
      "  rand int x;\n"
      "  rand int a [];\n"
      "  rand arr_t t;\n"
      "  rand D d;\n"
      "  function int f(); return 1; endfunction\n"
      "  constraint c1 { solve a.size() before x; disable soft a.size(); }\n"
      "  constraint c2 { solve t.size() before x; }\n"
      "  constraint c3 { solve d.q.size() before x; }\n"
      "  constraint c4 { x == f(); }\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 11, "A.1.10"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 12, "A.1.10"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 13, "A.1.10"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 14, "A.1.10"));
}

TEST(ConstraintElaboration, ParenthesesOnAClassHandlePrimaryAreErrors) {
  ElabFixture f;
  ElaborateSrc(
      "class D;\n"
      "  function int size(); return 1; endfunction\n"
      "endclass\n"
      "class C;\n"
      "  rand int x;\n"
      "  D d;\n"
      "  constraint c { solve d.size() before x; }\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 7, "A.1.10"));
}

TEST(ConstraintElaboration, ParenthesesOnAnInlineNonArrayPrimaryAreErrors) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  rand int x;\n"
      "  rand int a [];\n"
      "endclass\n"
      "module m;\n"
      "  int arr [];\n"
      "  initial begin\n"
      "    static C c = new;\n"
      "    void'(c.randomize() with { disable soft x.size(); });\n"
      "    void'(c.randomize() with { disable soft a.size(); });\n"
      "    void'(c.randomize() with { disable soft arr.size(); });\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 9, "A.1.10"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 10, "A.1.10"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNoArrayMethod, 11, "A.1.10"));
}

const char* const kNonArrayPrimaries[] = {
    "solve x.size() before y;", "solve f() before y;", "disable soft x.size();",
    "disable soft f();"};
const char* const kArrayMethodPrimaries[] = {
    "solve a.size() before y;", "disable soft a.size();",
    "solve a.sum() before y;", "solve q.pop_front() before y;"};

void ExpectNoArrayMethodReport(const std::string& src, bool reported,
                               const std::string& item) {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_EQ(static_cast<bool>(ReportedError(f.diag.Diagnostics(),
                                            kNoArrayMethod, 5, "A.1.10")),
            reported)
      << item;
}

std::string ObjectParenItem(ItemPlace place, const std::string& item) {
  return ItemIn(place,
                "rand int x, y; rand int a[]; rand int q[$]; "
                "function int f(); return 1; endfunction",
                item);
}

std::string ScopeParenItem(const std::string& item) {
  return ScopeItemIn("int x, y; int a[]; int q[$];", "x, y, a, q", item);
}

TEST(ConstraintElaboration,
     ParenthesesOnANonArrayPrimaryAreErrorsOutOfBlockAndInline) {
  for (ItemPlace place : {ItemPlace::kOutOfBlock, ItemPlace::kInline}) {
    for (const char* item : kNonArrayPrimaries) {
      ExpectNoArrayMethodReport(ObjectParenItem(place, item), true, item);
    }
    for (const char* item : kArrayMethodPrimaries) {
      ExpectNoArrayMethodReport(ObjectParenItem(place, item), false, item);
    }
  }
}

TEST(ConstraintElaboration,
     DISABLED_ParenthesesOnANonArrayPrimaryAreErrorsInScopeRandomize) {
  for (const char* item : kNonArrayPrimaries) {
    ExpectNoArrayMethodReport(ScopeParenItem(item), true, item);
  }
}

TEST(ConstraintElaboration,
     ParenthesesOnAnArrayArgumentsMethodAreAcceptedInScopeRandomize) {
  for (const char* item : kArrayMethodPrimaries) {
    ExpectNoArrayMethodReport(ScopeParenItem(item), false, item);
  }
}

}  // namespace
