#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr char kMessage[] =
    "a constraint subexpression holding a random variable shall be of an "
    "integral or real type";

TEST(ConstraintOperandTypes, ANonIntegralSubexpressionOverARandomVariable) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  rand bit [7:0] b;\n"
      "  randc bit [1:0] r;\n"
      "  string s;\n"
      "  constraint c1 { string'(r) == \"A\"; }\n"
      "  constraint c2 { $sformatf(\"%0d\", b) == s; }\n"
      "  constraint c3 { if (b > 1) { (b > 2 ? s : \"x\") == \"y\"; } }\n"
      "endclass\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 5, "18.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 6, "18.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 7, "18.3"));
}

TEST(ConstraintOperandTypes, ANonIntegralSubexpressionWithoutOne) {
  EXPECT_TRUE(
      ElabOk("class D;\n"
             "  rand int y;\n"
             "endclass\n"
             "class C;\n"
             "  rand bit [7:0] b;\n"
             "  rand D d;\n"
             "  string s;\n"
             "  int n;\n"
             "  constraint c { s == \"abc\" -> b == 1;\n"
             "                 string'(n) != s;\n"
             "                 d != null -> d.y > b;\n"
             "                 (b > 3 ? 1 : 2) == $countones(b); }\n"
             "endclass\n"));
}

TEST(ConstraintOperandTypes, AnInlineConstraintBlockIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  rand bit [7:0] b;\n"
      "endclass\n"
      "module m;\n"
      "  C obj = new;\n"
      "  initial void'(obj.randomize() with { string'(b) == \"A\"; });\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 6, "18.3"));
}

TEST(ConstraintOperandTypes, DISABLED_ScopeRandomizeWithIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  bit [7:0] b;\n"
      "  initial begin\n"
      "    void'(std::randomize(b) with { string'(b) == \"A\"; });\n"
      "    void'(std::randomize(b) with { $countones(b) == 2; });\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 4, "18.3"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kMessage, 5, "18.3"));
}

TEST(ConstraintOperandTypes, AnOutOfBlockConstraintIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  rand bit [7:0] b;\n"
      "  extern constraint bad;\n"
      "  extern constraint good;\n"
      "endclass\n"
      "constraint C::bad { string'(b) == \"A\"; }\n"
      "constraint C::good { $countones(b) == 2; }\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 6, "18.3"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kMessage, 7, "18.3"));
}

TEST(ConstraintOperandTypes, AStringInTheSecondArmIsJudgedAsInTheFirst) {
  ElabFixture f;
  ElaborateSrc(
      "int g;\n"
      "class C;\n"
      "  rand bit b;\n"
      "  int n;\n"
      "  string s;\n"
      "  constraint c1 { string'(g) == \"A\" -> b == 1; }\n"
      "  constraint c2 { (n > 0 ? \"x\" : s) == \"y\" -> b == 1; }\n"
      "  constraint c3 { (b ? \"x\" : s) == \"y\"; }\n"
      "endclass\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags, kMessage, 8, "18.3"));
  ExpectNoErrorOn(diags, {6, 7});
}

}  // namespace
