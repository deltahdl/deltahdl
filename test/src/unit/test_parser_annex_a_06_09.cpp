#include <gtest/gtest.h>

#include <cstddef>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"

using namespace delta;

namespace {

TEST(SubroutineCallStatementParsing, TaskCallAsStatement) {
  auto r = Parse(
      "module m;\n"
      "  initial foo(1, 2);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kExprStmt);
  ASSERT_NE(stmt->expr, nullptr);
  EXPECT_EQ(stmt->expr->kind, ExprKind::kCall);
}

TEST(SubroutineCallStatementParsing, SystemTaskCallAsStatement) {
  auto r = Parse(
      "module m;\n"
      "  initial $display(\"hi\");\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kExprStmt);
  ASSERT_NE(stmt->expr, nullptr);
  EXPECT_EQ(stmt->expr->kind, ExprKind::kSystemCall);
}

TEST(SubroutineCallStatementParsing, TaskCallRequiresSemicolon) {
  auto r = Parse(
      "module m;\n"
      "  initial foo(1, 2)\n"
      "endmodule\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected ';', got 'endmodule'", 3, "12.3"));
}

TEST(SubroutineCallStatementParsing, VoidCastOfFunctionCallAsStatement) {
  auto r = Parse(
      "module m;\n"
      "  initial void'(compute(3));\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kExprStmt);
  ASSERT_NE(stmt->expr, nullptr);
  EXPECT_EQ(stmt->expr->kind, ExprKind::kCast);
  EXPECT_EQ(stmt->expr->text, "void");
  ASSERT_NE(stmt->expr->lhs, nullptr);
  EXPECT_EQ(stmt->expr->lhs->kind, ExprKind::kCall);
}

TEST(SubroutineCallStatementParsing, VoidCastRequiresSemicolon) {
  auto r = Parse(
      "module m;\n"
      "  initial void'(compute(3))\n"
      "endmodule\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected ';', got 'endmodule'", 3, "12.3"));
}

TEST(SubroutineCallStatementParsing, VoidCastOfNonCallIsRejected) {
  auto r = Parse(
      "module m;\n"
      "  initial void'(a + b);\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "a void cast discards a function call's return value", 2,
      "A.6.9"));
}

TEST(SubroutineCallStatementParsing, VoidCastInExpressionIsRejected) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    x = void'(compute(3));\n"
      "    if (void'(compute(3))) y = 1;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "a void cast is a statement, void'(function_subroutine_call);",
      3, "A.6.9"));
  EXPECT_TRUE(ReportedError(
      r.diags, "a void cast is a statement, void'(function_subroutine_call);",
      4, "A.6.9"));
}

TEST(SubroutineCallStatementParsing, VoidCastOfEveryCallForm) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    void'(compute(3));\n"
      "    void'(obj.next());\n"
      "    lbl: void'($urandom());\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* block = InitialBody(r);
  ASSERT_NE(block, nullptr);
  ASSERT_EQ(block->kind, StmtKind::kBlock);
  ASSERT_EQ(block->stmts.size(), 3u);
  for (auto* stmt : block->stmts) {
    EXPECT_EQ(stmt->kind, StmtKind::kExprStmt);
    ASSERT_NE(stmt->expr, nullptr);
    EXPECT_EQ(stmt->expr->kind, ExprKind::kCast);
    EXPECT_EQ(stmt->expr->text, "void");
  }
  EXPECT_EQ(block->stmts[1]->expr->lhs->kind, ExprKind::kCall);
  EXPECT_EQ(block->stmts[2]->expr->lhs->kind, ExprKind::kSystemCall);
  EXPECT_EQ(block->stmts[2]->label, "lbl");
}

TEST(SubroutineCallStatementParsing, VoidCastOfACallWithAClauseAndNoParens) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    void'(q.find with (item > 1));\n"
      "    void'(q.sum with (item * 2));\n"
      "    void'(obj.randomize with { x > 0; });\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* block = InitialBody(r);
  ASSERT_NE(block, nullptr);
  ASSERT_EQ(block->stmts.size(), 3u);
  for (auto* stmt : block->stmts) {
    ASSERT_NE(stmt->expr, nullptr);
    EXPECT_EQ(stmt->expr->kind, ExprKind::kCast);
  }
}

TEST(SubroutineCallStatementParsing, ABareNewIsNoStatement) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    new;\n"
      "    new c;\n"
      "    new[4];\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "'new' is no subroutine call", 3, "A.6.9"));
  EXPECT_TRUE(
      ReportedError(r.diags, "'new' is no subroutine call", 4, "A.6.9"));
  EXPECT_TRUE(
      ReportedError(r.diags, "'new' is no subroutine call", 5, "A.6.9"));
}

TEST(SubroutineCallStatementParsing, SuperNewIsAStatement) {
  auto r = Parse(
      "class B; function new(int x); endfunction endclass\n"
      "class D extends B;\n"
      "  function new();\n"
      "    super.new(3);\n"
      "  endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(SubroutineCallStatementParsing, VoidCastOfACallWithoutItsArguments) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    void'(obj.get);\n"
      "    void'(obj.randomize);\n"
      "    void'(get);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* block = InitialBody(r);
  ASSERT_NE(block, nullptr);
  ASSERT_EQ(block->stmts.size(), 3u);
  EXPECT_EQ(block->stmts[0]->expr->lhs->kind, ExprKind::kMemberAccess);
  EXPECT_EQ(block->stmts[2]->expr->lhs->kind, ExprKind::kIdentifier);
}

void ExpectCastRootedCall(const Stmt* stmt) {
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kExprStmt);
  ASSERT_NE(stmt->expr, nullptr);
  ASSERT_EQ(stmt->expr->kind, ExprKind::kCall);
  ASSERT_NE(stmt->expr->lhs, nullptr);
  ASSERT_EQ(stmt->expr->lhs->kind, ExprKind::kMemberAccess);
  EXPECT_EQ(stmt->expr->lhs->lhs->kind, ExprKind::kCast);
}

TEST(SubroutineCallStatementParsing,
     ACallRootedInACastToANamedTypeIsAStatement) {
  auto r = Parse(
      "class K;\n  function void g(); endfunction\nendclass\n"
      "typedef K KT;\n"
      "package pk;\n  class K;\n    function void g(); endfunction\n"
      "  endclass\nendpackage\n"
      "class C;\n  class D;\n    function void g(); endfunction\n"
      "  endclass\nendclass\n"
      "class P #(int W = 1);\n  function void g(); endfunction\nendclass\n"
      "module m;\n"
      "  K h;\n"
      "  initial begin\n"
      "    K h2;\n"
      "    K'(h).g();\n"
      "    KT'(h).g();\n"
      "    pk::K'(h).g();\n"
      "    $unit::K'(h).g();\n"
      "    C::D'(h).g();\n"
      "    P#(8)'(h).g();\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* block = InitialBody(r);
  ASSERT_NE(block, nullptr);
  ASSERT_EQ(block->stmts.size(), 7u);
  EXPECT_EQ(block->stmts[0]->kind, StmtKind::kVarDecl);
  EXPECT_EQ(block->stmts[0]->var_name, "h2");
  for (std::size_t i = 1; i < block->stmts.size(); ++i) {
    ExpectCastRootedCall(block->stmts[i]);
  }
}

TEST(SubroutineCallStatementParsing,
     ACallRootedInACastIsAStatementOfEverySubroutineBody) {
  auto r = Parse(
      "class K;\n  function void g(); endfunction\nendclass\n"
      "class E;\n  K h;\n  function void f();\n    K'(h).g();\n"
      "  endfunction\nendclass\n"
      "module m;\n  K h;\n"
      "  task t;\n    K'(h).g();\n  endtask\n"
      "  function void f();\n    K'(h).g();\n  endfunction\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  const ModuleItem* task = FirstItem(r, ModuleItemKind::kTaskDecl);
  const ModuleItem* func = FirstItem(r, ModuleItemKind::kFunctionDecl);
  ASSERT_NE(task, nullptr);
  ASSERT_NE(func, nullptr);
  ASSERT_EQ(task->func_body_stmts.size(), 1u);
  ASSERT_EQ(func->func_body_stmts.size(), 1u);
  ExpectCastRootedCall(task->func_body_stmts[0]);
  ExpectCastRootedCall(func->func_body_stmts[0]);
  ASSERT_EQ(r.cu->classes.size(), 2u);
  const ModuleItem* method = nullptr;
  for (const ClassMember* member : r.cu->classes[1]->members) {
    if (member->kind == ClassMemberKind::kMethod) method = member->method;
  }
  ASSERT_NE(method, nullptr);
  ASSERT_EQ(method->func_body_stmts.size(), 1u);
  ExpectCastRootedCall(method->func_body_stmts[0]);
}

TEST(SubroutineCallStatementParsing, OnlyAVoidCastStandsAroundACallStatement) {
  auto r = Parse(
      "module m;\n"
      "  function int f(); return 1; endfunction\n"
      "  initial begin\n"
      "    f();\n"
      "    void'(f());\n"
      "    int'(f());\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "an expression statement is a subroutine call or an increment or "
      "decrement; this expression is neither",
      6, "A.6.4"));
  EXPECT_EQ(r.diags.ErrorCount(), 1u);
  auto* block = InitialBody(r);
  ASSERT_NE(block, nullptr);
  ASSERT_EQ(block->stmts.size(), 3u);
  EXPECT_EQ(SubroutineCallOfStmt(block->stmts[0]), block->stmts[0]->expr);
  EXPECT_EQ(SubroutineCallOfStmt(block->stmts[1]), block->stmts[1]->expr->lhs);
  EXPECT_EQ(SubroutineCallOfStmt(block->stmts[2]), nullptr);
}

}  // namespace
