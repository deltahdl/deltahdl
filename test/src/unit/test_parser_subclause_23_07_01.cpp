#include <gtest/gtest.h>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

TEST(ScopeResolutionPrefixParsing, ExpressionPrefixTreeStructure) {
  auto r = Parse(
      "module t;\n"
      "  initial x = Pkg::val;\n"
      "endmodule\n");
  auto* rhs = FirstInitialRHS(r);
  ASSERT_NE(rhs, nullptr);
  EXPECT_EQ(rhs->kind, ExprKind::kMemberAccess);
  ASSERT_NE(rhs->lhs, nullptr);
  EXPECT_EQ(rhs->lhs->kind, ExprKind::kIdentifier);
  EXPECT_EQ(rhs->lhs->text, "Pkg");
  ASSERT_NE(rhs->rhs, nullptr);
  EXPECT_EQ(rhs->rhs->kind, ExprKind::kIdentifier);
  EXPECT_EQ(rhs->rhs->text, "val");
}

TEST(ScopeResolutionPrefixParsing, TypePrefixPopulatesScopeName) {
  auto r = Parse(
      "module t;\n"
      "  Scope::my_type x;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& dt = r.cu->modules[0]->items[0]->data_type;
  EXPECT_EQ(dt.kind, DataTypeKind::kNamed);
  EXPECT_EQ(dt.scope_name, "Scope");
  EXPECT_EQ(dt.type_name, "my_type");
}

TEST(ScopeResolutionPrefixParsing, AnOperatorWithNoNameBehindItIsReported) {
  auto r = Parse(
      "module t;\n"
      "  int a[2];\n"
      "  initial x = a[0]::;\n"
      "endmodule\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected identifier, got ';'", 3, "23.7.1"));
}

}  // namespace
