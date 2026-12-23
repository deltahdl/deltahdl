#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/expr_substitute.h"

using namespace delta;

namespace {

TEST(PropertyInstanceParsing, NestedPropertyInstanceCaptured) {
  auto r = Parse(
      "module m;\n"
      "  property leaf(x);\n"
      "    @(posedge clk) x;\n"
      "  endproperty\n"
      "  property root;\n"
      "    @(posedge clk) leaf(a);\n"
      "  endproperty\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  ModuleItem* root = nullptr;
  for (auto* item : r.cu->modules[0]->items) {
    if (item->kind == ModuleItemKind::kPropertyDecl && item->name == "root") {
      root = item;
      break;
    }
  }
  ASSERT_NE(root, nullptr);
  bool captured = false;
  for (auto ref : root->prop_instance_refs) {
    if (ref == "leaf") captured = true;
  }
  EXPECT_TRUE(captured);
}

TEST(PropertyInstanceParsing, FormalArgsCapturedForRewrite) {
  auto r = Parse(
      "module m;\n"
      "  property leaf(x, y);\n"
      "    @(posedge clk) x |-> y;\n"
      "  endproperty\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* leaf = FindItemByKind(r, ModuleItemKind::kPropertyDecl);
  ASSERT_NE(leaf, nullptr);
  EXPECT_EQ(leaf->prop_formals.size(), 2u);
}

TEST(PropertyInstanceParsing, AFormalGivenNoActualKeepsItsPlaceInTheBody) {
  auto r = Parse(
      "module m;\n"
      "  logic clk, a, b;\n"
      "  property p(x, y); @(posedge clk) x == y; endproperty\n"
      "  assert property (p(a, b));\n"
      "  assert property (p(a));\n"
      "  assert property (p(a, ));\n"
      "  assert property (p(, b));\n"
      "  assert property (p(.y(b), .x()));\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_FALSE(r.has_errors);
  const ModuleItem* decl = FindItemByKind(r, ModuleItemKind::kPropertyDecl);
  ASSERT_NE(decl, nullptr);
  ASSERT_NE(decl->prop_body_expr, nullptr);
  std::vector<std::string> bodies;
  for (const ModuleItem* item : r.cu->modules[0]->items) {
    if (item->kind != ModuleItemKind::kAssertProperty) continue;
    const Expr* body = SubstituteFormals(
        decl->prop_body_expr,
        BindActuals(decl->prop_formals, item->assert_expr), r.arena);
    ASSERT_NE(body->lhs, nullptr);
    ASSERT_NE(body->rhs, nullptr);
    bodies.push_back(std::string(body->lhs->text) +
                     " == " + std::string(body->rhs->text));
  }
  EXPECT_EQ(bodies, (std::vector<std::string>{"a == b", "a == y", "a == y",
                                              "x == b", "x == b"}));
}

}  // namespace
