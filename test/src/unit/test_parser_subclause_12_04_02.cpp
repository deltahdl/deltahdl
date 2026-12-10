#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <utility>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_stmt.h"

using namespace delta;
namespace {

TEST(QualifiedIfParsing, PriorityIfWithElse) {
  auto r = Parse(
      "module t;\n"
      "  initial begin\n"
      "    priority if (a[2:1] == 0) x = 0;\n"
      "    else if (a[2] == 0) x = 1;\n"
      "    else x = 2;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kIf);
  EXPECT_EQ(stmt->qualifier, CaseQualifier::kPriority);

  ASSERT_NE(stmt->else_branch, nullptr);
  ASSERT_NE(stmt->else_branch->else_branch, nullptr);
}

TEST(QualifiedIfParsing, UniqueIfInAlwaysComb) {
  auto r = Parse(
      "module m;\n"
      "  logic [1:0] sel;\n"
      "  logic [3:0] out;\n"
      "  always_comb begin\n"
      "    unique if (sel == 2'b00)\n"
      "      out = 4'd0;\n"
      "    else if (sel == 2'b01)\n"
      "      out = 4'd1;\n"
      "    else if (sel == 2'b10)\n"
      "      out = 4'd2;\n"
      "    else\n"
      "      out = 4'd3;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* block = FirstAlwaysCombStmt(r);
  ASSERT_NE(block, nullptr);
  ASSERT_EQ(block->kind, StmtKind::kBlock);
  ASSERT_GE(block->stmts.size(), 1u);
  auto* stmt = block->stmts[0];
  EXPECT_EQ(stmt->kind, StmtKind::kIf);
  EXPECT_EQ(stmt->qualifier, CaseQualifier::kUnique);
  EXPECT_NE(stmt->then_branch, nullptr);
  EXPECT_NE(stmt->else_branch, nullptr);
}

TEST(QualifiedIfParsing, UniqueIfWithElse) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    unique if (a) x = 1;\n"
      "    else x = 0;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kIf);
  EXPECT_EQ(stmt->qualifier, CaseQualifier::kUnique);
}

TEST(QualifiedIfParsing, Unique0IfNoElse) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    unique0 if (a) x = 1;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->qualifier, CaseQualifier::kUnique0);
}

TEST(QualifiedIfParsing, UniqueIfElseIfElse) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    unique if (a == 0) x = 1;\n"
      "    else if (a == 1) x = 2;\n"
      "    else if (a == 2) x = 3;\n"
      "    else x = 4;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kIf);
  EXPECT_EQ(stmt->qualifier, CaseQualifier::kUnique);

  ASSERT_NE(stmt->else_branch, nullptr);
  EXPECT_EQ(stmt->else_branch->kind, StmtKind::kIf);
  EXPECT_EQ(stmt->else_branch->qualifier, CaseQualifier::kNone);
}

TEST(QualifiedIfParsing, Unique0IfElseIfNoFinalElse) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    unique0 if (a) x = 1;\n"
      "    else if (b) x = 2;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kIf);
  EXPECT_EQ(stmt->qualifier, CaseQualifier::kUnique0);
}

TEST(QualifiedIfParsing, PriorityIfNoFinalElse) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    priority if (a) x = 1;\n"
      "    else if (b) x = 2;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->qualifier, CaseQualifier::kPriority);
  ASSERT_NE(stmt->else_branch, nullptr);
  EXPECT_EQ(stmt->else_branch->kind, StmtKind::kIf);
  EXPECT_EQ(stmt->else_branch->else_branch, nullptr);
}

TEST(QualifiedIfParsing, Unique0IfWithElse) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    unique0 if (a) x = 1;\n"
      "    else if (b) x = 2;\n"
      "    else x = 3;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->qualifier, CaseQualifier::kUnique0);
  ASSERT_NE(stmt->else_branch, nullptr);
  EXPECT_EQ(stmt->else_branch->kind, StmtKind::kIf);
  EXPECT_NE(stmt->else_branch->else_branch, nullptr);
}

TEST(QualifiedIfParsing, QualifiedElseIfRejectedAfterUniqueOuter) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    unique if (a) x = 1;\n"
      "    else unique if (b) x = 2;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "unique, unique0, or priority cannot appear on an "
                            "else-if branch",
                            4, "12.4.2"));
}

TEST(QualifiedIfParsing, QualifiedElseIfRejectedAfterPriorityOuter) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    priority if (a) x = 1;\n"
      "    else priority if (b) x = 2;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "unique, unique0, or priority cannot appear on an "
                            "else-if branch",
                            4, "12.4.2"));
}

TEST(QualifiedIfParsing, QualifiedElseIfRejectedAfterUnique0Outer) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    unique0 if (a) x = 1;\n"
      "    else unique0 if (b) x = 2;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "unique, unique0, or priority cannot appear on an "
                            "else-if branch",
                            4, "12.4.2"));
}

TEST(QualifiedIfParsing, QualifiedElseIfRejectedDeepInChain) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    unique if (a) x = 1;\n"
      "    else if (b) x = 2;\n"
      "    else priority if (c) x = 3;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "unique, unique0, or priority cannot appear on an "
                            "else-if branch",
                            5, "12.4.2"));
}

TEST(QualifiedIfParsing, UnqualifiedOuterAllowsQualifiedElseIf) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    if (a) x = 1;\n"
      "    else unique if (b) x = 2;\n"
      "    else x = 3;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(QualifiedIfParsing, BeginEndPermitsNestedQualifiedIf) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    unique if (a) x = 1;\n"
      "    else begin\n"
      "      priority if (b) x = 2;\n"
      "      else x = 3;\n"
      "    end\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(QualifiedIfParsing, NestedQualifiedIfs) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    priority if (a) begin\n"
      "      unique if (b) x = 1;\n"
      "      else x = 2;\n"
      "    end else begin\n"
      "      x = 3;\n"
      "    end\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* outer = FirstInitialStmt(r);
  ASSERT_NE(outer, nullptr);
  EXPECT_EQ(outer->qualifier, CaseQualifier::kPriority);
  ASSERT_NE(outer->then_branch, nullptr);
  EXPECT_EQ(outer->then_branch->kind, StmtKind::kBlock);
  auto* inner = outer->then_branch->stmts[0];
  ASSERT_NE(inner, nullptr);
  EXPECT_EQ(inner->qualifier, CaseQualifier::kUnique);
}

TEST(QualifiedIfParsing, QualifierBeforeAStatementThatIsNoIfOrCaseRejected) {
  auto r = Parse(
      "module m;\n"
      "  int x;\n"
      "  initial begin\n"
      "    priority x = 1;\n"
      "    unique begin x = 2; end\n"
      "    unique0 repeat (2) x++;\n"
      "    unique if (x) x = 3;\n"
      "    priority casez (x) 1: x = 4; default: ; endcase\n"
      "  end\n"
      "endmodule\n");
  for (uint32_t line : {4u, 5u, 6u}) {
    EXPECT_TRUE(ReportedError(r.diags,
                              "unique, unique0 and priority may qualify only "
                              "an if or a case statement",
                              line, "12.4"));
  }
  for (uint32_t line : {7u, 8u}) {
    EXPECT_FALSE(ReportedError(r.diags,
                               "unique, unique0 and priority may qualify only "
                               "an if or a case statement",
                               line, "12.4"));
  }
}

constexpr std::pair<const char*, const char*> kProceduralPlaces[] = {
    {"module m;\n  function void f();\n", "  endfunction\nendmodule\n"},
    {"module m;\n  task t();\n", "  endtask\nendmodule\n"},
    {"module m;\n  final begin\n", "  end\nendmodule\n"},
    {"module m;\n  always_comb begin\n", "  end\nendmodule\n"},
    {"class c;\n  function void f();\n", "  endfunction\nendclass\n"},
    {"class c;\n  task t();\n", "  endtask\nendclass\n"},
    {"interface i;\n  initial begin\n", "  end\nendinterface\n"},
    {"program p;\n  initial begin\n", "  end\nendprogram\n"},
    {"package q;\n  function void f();\n", "  endfunction\nendpackage\n"},
    {"function void f();\n  begin\n", "  end\nendfunction\n"},
};

TEST(QualifiedIfParsing, AQualifiedElseIfIsReportedInEveryProceduralPlace) {
  for (const auto& [kHead, kTail] : kProceduralPlaces) {
    for (const char* inner : {"unique", "unique0", "priority"}) {
      std::string src = std::string(kHead) +
                        "    priority if (a) x = 1;\n    else " + inner +
                        " if (b) x = 2;\n" + kTail;
      auto r = Parse(src);
      EXPECT_TRUE(ReportedError(r.diags,
                                "unique, unique0, or priority cannot appear "
                                "on an else-if branch",
                                4, "12.4.2"))
          << src;
    }
  }
}

TEST(QualifiedIfParsing, AQualifiedIfInABlockAfterElseIsAcceptedInEveryPlace) {
  for (const auto& [kHead, kTail] : kProceduralPlaces) {
    std::string src = std::string(kHead) +
                      "    unique if (a) x = 1;\n"
                      "    else begin unique0 if (b) x = 2; end\n" +
                      kTail;
    auto r = Parse(src);
    ASSERT_NE(r.cu, nullptr);
    EXPECT_FALSE(r.has_errors) << src;
  }
}

}  // namespace
