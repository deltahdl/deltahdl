#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

using namespace delta;
namespace {

TEST(ClassConstructorParsing, BlockingAssignment_ClassNew) {
  auto r = Parse(
      "module m;\n"
      "  initial begin obj = new; end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kBlockingAssign);
}

TEST(ClassConstructorParsing, BlockingAssignment_ClassNewWithArgs) {
  auto r = Parse(
      "module m;\n"
      "  initial begin obj = new(1, 2); end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kBlockingAssign);
}

TEST(ClassConstructorParsing, DeclarationNewWithArgs) {
  auto r = Parse(
      "class C;\n"
      "  function new(int a, int b);\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  C c = new(1, 2);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(ClassConstructorParsing, ConstructorStaticError) {
  auto r = Parse(
      "class C;\n"
      "  static function new();\n"
      "  endfunction\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "'new' is declared static here, which a constructor never is", 2,
      "8.7"));
}

TEST(ClassConstructorParsing, ConstructorVirtualError) {
  auto r = Parse(
      "class C;\n"
      "  virtual function new();\n"
      "  endfunction\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "'new' is declared virtual here, which a constructor never is",
      2, "8.7"));
}

TEST(ClassConstructorParsing, ConstructorNoReturnType) {
  auto r = Parse(
      "class C;\n"
      "  function new();\n"
      "  endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_FALSE(r.cu->classes.empty());
  auto* method = FindMethodMember(r.cu->classes[0]);
  ASSERT_NE(method, nullptr);
  EXPECT_EQ(method->name, "new");
}

TEST(ClassConstructorParsing, ConstructorWithDefaultArgs) {
  auto r = Parse(
      "class Packet;\n"
      "  int command;\n"
      "  bit [12:0] address;\n"
      "  int cmd_time;\n"
      "  function new(int cmd = 0, bit [12:0] adrs = 0, int t = 0);\n"
      "    command = cmd;\n"
      "    address = adrs;\n"
      "    cmd_time = t;\n"
      "  endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(ClassConstructorParsing, ConstructorEndlabelNew) {
  auto r = Parse(
      "class C;\n"
      "  function new();\n"
      "  endfunction : new\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(ClassConstructorParsing, PropertyWithExplicitDefault) {
  auto r = Parse(
      "class C;\n"
      "  int c1 = 1;\n"
      "  int c2 = 1;\n"
      "  int c3 = 1;\n"
      "  function new(int a);\n"
      "    c2 = 2;\n"
      "    c3 = a;\n"
      "  endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(ClassConstructorParsing, DerivedClassWithPropertyDefaults) {
  auto r = Parse(
      "class C;\n"
      "  int c1 = 1;\n"
      "  function new(int a);\n"
      "    c1 = a;\n"
      "  endfunction\n"
      "endclass\n"
      "class D extends C;\n"
      "  int d1 = 4;\n"
      "  function new;\n"
      "    super.new(d1);\n"
      "  endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(ClassConstructorParsing, DeclarationClassNewNoArgs) {
  auto r = Parse(
      "class C;\n"
      "endclass\n"
      "module m;\n"
      "  C c = new;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(ClassConstructorParsing, NewCallNamedFromTheFirstArgument) {
  auto r = Parse(
      "module m;\n"
      "  initial begin obj = new(.orig_type(t), .full_inst_path(p)); end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  ASSERT_EQ(stmt->kind, StmtKind::kBlockingAssign);
  ASSERT_NE(stmt->rhs, nullptr);
  EXPECT_EQ(stmt->rhs->kind, ExprKind::kCall);
  EXPECT_EQ(stmt->rhs->text, "new");
  ASSERT_EQ(stmt->rhs->arg_names.size(), 2u);
  EXPECT_EQ(stmt->rhs->arg_names[0], "orig_type");
  EXPECT_EQ(stmt->rhs->arg_names[1], "full_inst_path");
  ASSERT_EQ(stmt->rhs->args.size(), 2u);
  ASSERT_NE(stmt->rhs->args[0], nullptr);
  EXPECT_EQ(stmt->rhs->args[0]->text, "t");
  ASSERT_NE(stmt->rhs->args[1], nullptr);
  EXPECT_EQ(stmt->rhs->args[1]->text, "p");
}

TEST(ClassConstructorParsing, NewCallOrderedThenNamed) {
  auto r = Parse(
      "module m;\n"
      "  initial begin obj = new(1, 2, .c(3)); end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  ASSERT_NE(stmt->rhs, nullptr);
  EXPECT_EQ(stmt->rhs->kind, ExprKind::kCall);
  EXPECT_EQ(stmt->rhs->args.size(), 3u);
  ASSERT_EQ(stmt->rhs->arg_names.size(), 1u);
  EXPECT_EQ(stmt->rhs->arg_names[0], "c");
}

TEST(ClassConstructorParsing, NewCallNamedArgumentWithoutAValue) {
  auto r = Parse(
      "module m;\n"
      "  initial begin obj = new(.a(), .b(1)); end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  ASSERT_NE(stmt->rhs, nullptr);
  EXPECT_EQ(stmt->rhs->kind, ExprKind::kCall);
  ASSERT_EQ(stmt->rhs->arg_names.size(), 2u);
  ASSERT_EQ(stmt->rhs->args.size(), 2u);
  EXPECT_EQ(stmt->rhs->args[0], nullptr);
  ASSERT_NE(stmt->rhs->args[1], nullptr);
}

TEST(ClassConstructorParsing, DeclarationNewCallNamedArguments) {
  auto r = Parse(
      "class C;\n"
      "  function new(int a, int b);\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  C c = new(.b(2), .a(1));\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(ClassConstructorParsing, ConstructorWithAReturnTypeIsError) {
  auto r = Parse(
      "class C;\n"
      "  function void new(); endfunction\n"
      "endclass\n"
      "class D;\n"
      "  extern function int new(int a);\n"
      "endclass\n"
      "function logic D::new(int a); endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  const int kLines[] = {2, 5, 7};
  for (int line : kLines) {
    EXPECT_TRUE(ReportedError(r.diags,
                              "'new' is declared with a return type here, "
                              "which a constructor never has",
                              line, "8.7"));
  }
  ASSERT_FALSE(r.cu->classes.empty());
  ASSERT_FALSE(r.cu->classes[0]->members.empty());
  const auto* ctor = r.cu->classes[0]->members[0]->method;
  ASSERT_NE(ctor, nullptr);
  EXPECT_EQ(ctor->name, "new");
  EXPECT_EQ(ctor->return_type.kind, DataTypeKind::kImplicit);
}

TEST(ClassConstructorParsing, ConstructorWithoutAReturnTypeIsAccepted) {
  auto r = Parse(
      "class C;\n"
      "  extern function new(int a);\n"
      "  extern function C make();\n"
      "endclass\n"
      "function C::new(int a); endfunction\n"
      "function C C::make(); return null; endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(ClassConstructorParsing, StaticOrVirtualPrototypeOfNewIsReported) {
  auto r = Parse(
      "class C;\n"
      "  extern static function new();\n"
      "endclass\n"
      "class D;\n"
      "  extern virtual function new();\n"
      "endclass\n"
      "virtual class E;\n"
      "  pure virtual function new();\n"
      "endclass\n"
      "class G;\n"
      "  extern protected function new();\n"
      "endclass\n"
      "function G::new(); endfunction\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "'new' is declared static here, which a constructor never is", 2,
      "8.7"));
  for (const uint32_t kLine : {5u, 8u}) {
    EXPECT_TRUE(ReportedError(
        r.diags, "'new' is declared virtual here, which a constructor never is",
        kLine, "8.7"))
        << kLine;
  }
  for (const uint32_t kLine : {11u, 13u}) {
    EXPECT_FALSE(ErrorOnLine(r.diags, kLine)) << kLine;
  }
}

TEST(ClassConstructorParsing, ConstructorDeclaredAsATaskIsReported) {
  auto r = Parse(
      "class F;\n"
      "  task new(); endtask\n"
      "endclass\n"
      "class H;\n"
      "  function new(); endfunction\n"
      "endclass\n");
  EXPECT_TRUE(ErrorOnLine(r.diags, 2));
  EXPECT_FALSE(ErrorOnLine(r.diags, 5));
}

TEST(ClassConstructorParsing, AStaticVirtualNewIsReportedAsAConstructorAlone) {
  auto r = Parse(
      "class C;\n"
      "  static virtual function new();\n"
      "  endfunction\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "'new' is declared static here, which a constructor never is", 2,
      "8.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "'new' is declared virtual here, which a constructor never is",
      2, "8.7"));
  EXPECT_EQ(r.diags.ErrorCount(), 2u);
}

}  // namespace
