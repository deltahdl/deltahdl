#include <gtest/gtest.h>

#include "fixture_parser.h"
#include "helpers_reported_error.h"
#include "parser/ast_class.h"

using namespace delta;

namespace {

TEST(StaticMethodParsing, StaticMethodInstanceDotCall) {
  EXPECT_TRUE(
      ParseOk("class C;\n"
              "  static function int helper();\n"
              "    return 1;\n"
              "  endfunction\n"
              "endclass\n"
              "module m;\n"
              "  C c;\n"
              "  initial begin\n"
              "    automatic int x;\n"
              "    x = c.helper();\n"
              "  end\n"
              "endmodule\n"));
}

TEST(StaticMethodParsing, StaticQualifierAutoLifetimeLegal) {
  EXPECT_TRUE(
      ParseOk("class C;\n"
              "  static function automatic void foo();\n"
              "  endfunction\n"
              "endclass\n"));
}

TEST(StaticMethodParsing, StaticFunctionDeclaration) {
  auto r = Parse(
      "class id;\n"
      "  static int current;\n"
      "  static function int next_id();\n"
      "    return current;\n"
      "  endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* cls = r.cu->classes[0];
  ASSERT_GE(cls->members.size(), 2u);
  auto* m = cls->members[1];
  EXPECT_EQ(m->kind, ClassMemberKind::kMethod);
  EXPECT_TRUE(m->is_static);
  EXPECT_EQ(m->method->name, "next_id");
}

TEST(StaticMethodParsing, StaticTaskDeclaration) {
  auto r = Parse(
      "class Logger;\n"
      "  static task log_msg();\n"
      "  endtask\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* cls = r.cu->classes[0];
  ASSERT_GE(cls->members.size(), 1u);
  EXPECT_EQ(cls->members[0]->kind, ClassMemberKind::kMethod);
  EXPECT_TRUE(cls->members[0]->is_static);
}

TEST(StaticMethodParsing, StaticVirtualFunctionError) {
  auto r = Parse(
      "class C;\n"
      "  static virtual function int foo();\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "this method is declared both static and virtual, which no method can be",
      2, "8.10"));
}

TEST(StaticMethodParsing, StaticVirtualTaskError) {
  auto r = Parse(
      "class C;\n"
      "  virtual static task bar();\n"
      "  endtask\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "this method is declared both static and virtual, which no method can be",
      2, "8.10"));
}

TEST(StaticMethodParsing, StaticFlagPropagatedToMethod) {
  auto r = Parse(
      "class C;\n"
      "  static function void work(ref int r);\n"
      "  endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_TRUE(m->is_static);
  EXPECT_TRUE(m->method->is_static_method);
  EXPECT_FALSE(m->method->is_static);
  EXPECT_FALSE(m->is_virtual);
}

TEST(StaticMethodParsing, StaticLifetimeSetsTheLifetimeFlagAlone) {
  auto r = Parse(
      "class TwoTasks;\n"
      "  task static t2();\n"
      "  endtask\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "class method shall not have static lifetime", 2, "8.6"));
  ASSERT_NE(r.cu, nullptr);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_FALSE(m->is_static);
  EXPECT_TRUE(m->method->is_static);
  EXPECT_FALSE(m->method->is_static_method);
}

TEST(StaticMethodParsing, StaticLifetimeFunctionRejected) {
  auto r = Parse(
      "class C;\n"
      "  function static int f();\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "class method shall not have static lifetime", 2, "8.6"));
}

TEST(StaticMethodParsing, StaticLifetimeTaskRejected) {
  auto r = Parse(
      "class TwoTasks;\n"
      "  task static t2();\n"
      "  endtask\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "class method shall not have static lifetime", 2, "8.6"));
}

}  // namespace
