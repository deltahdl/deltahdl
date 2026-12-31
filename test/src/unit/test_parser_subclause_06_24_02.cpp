#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "elaborator/type_eval.h"
#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"

using namespace delta;

namespace {

constexpr uint32_t kCallLine = 4;

constexpr const char* kPlaces[] = {
    "module t;\n"
    "  int x, k;\n"
    "  initial begin\n"
    "    @;\n"
    "  end\n"
    "endmodule\n",
    "class C;\n"
    "  int x, k;\n"
    "  function void m();\n"
    "    @;\n"
    "  endfunction\n"
    "endclass\n",
    "package p;\n"
    "  int x, k;\n"
    "  function void f();\n"
    "    @;\n"
    "  endfunction\n"
    "endpackage\n"};

std::string Placed(const std::string& place, const std::string& call) {
  std::string src = place;
  return src.replace(src.find('@'), 1, call);
}

void ExpectReportedInEveryPlace(const std::string& call,
                                const std::string& message) {
  for (const std::string kPlace : kPlaces) {
    for (const std::string& stmt : {call, "k = " + call}) {
      const std::string kSrc = Placed(kPlace, stmt);
      EXPECT_TRUE(
          ReportedError(Parse(kSrc).diags, message, kCallLine, "6.24.2"))
          << kSrc;
    }
  }
}

TEST(DynamicCastParsing, DynamicCastTask) {
  EXPECT_TRUE(
      ParseOk("module t;\n"
              "  typedef enum { A, B, C } abc_t;\n"
              "  initial begin\n"
              "    abc_t e;\n"
              "    $cast(e, 1);\n"
              "  end\n"
              "endmodule\n"));
}

TEST(DynamicCastParsing, DynamicCastFunction) {
  EXPECT_TRUE(
      ParseOk("module t;\n"
              "  typedef enum { X, Y, Z } xyz_t;\n"
              "  initial begin\n"
              "    xyz_t e;\n"
              "    int ok;\n"
              "    ok = $cast(e, 2);\n"
              "  end\n"
              "endmodule\n"));
}

TEST(DynamicCastParsing, DynamicCastCall) {
  auto r = Parse(
      "module t;\n"
      "  initial begin\n"
      "    $cast(d, b);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kExprStmt);
  ASSERT_NE(stmt->expr, nullptr);
  EXPECT_EQ(stmt->expr->kind, ExprKind::kSystemCall);
  EXPECT_EQ(stmt->expr->callee, "$cast");
  EXPECT_EQ(stmt->expr->args.size(), 2u);
}

TEST(DynamicCastParsing, DynamicCastInCondition) {
  auto r = Parse(
      "module t;\n"
      "  initial begin\n"
      "    if ($cast(d, b))\n"
      "      $display(\"cast ok\");\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->kind, StmtKind::kIf);
}

TEST(DynamicCastParsing, DynamicCastWithExpression) {
  EXPECT_TRUE(ParseOk(
      "module t;\n"
      "  typedef enum {RED, GREEN, BLUE, YELLOW, WHITE, BLACK} Colors;\n"
      "  Colors col;\n"
      "  initial begin\n"
      "    $cast(col, 2 + 3);\n"
      "  end\n"
      "endmodule\n"));
}

TEST(DynamicCastParsing, ACallWithoutItsTwoArgumentsIsReported) {
  for (const std::string kCall : {"$cast", "$cast()", "$cast(x)", "$cast(, 5)",
                                  "$cast(x, )", "$cast(x, 5, 6)"}) {
    ExpectReportedInEveryPlace(
        kCall, "$cast takes a destination variable and a source expression");
  }
}

TEST(DynamicCastParsing, ADestinationThatIsNoVariableIsReported) {
  for (const std::string kCall : {"$cast(5, x)", "$cast(x + 1, 5)"}) {
    for (const std::string kPlace : kPlaces) {
      const std::string kSrc = Placed(kPlace, kCall);
      EXPECT_TRUE(ReportedError(Parse(kSrc).diags,
                                "the destination of $cast must be a variable",
                                kCallLine, "6.24.2"))
          << kSrc;
    }
  }
}

TEST(DynamicCastParsing, AConcatenationIsADestination) {
  EXPECT_TRUE(ParseOk(Placed(kPlaces[0], "$cast({x, k}, 5)")));
}

TEST(DynamicCastParsing, ACallWithItsTwoArgumentsIsAcceptedInEveryPlace) {
  for (const std::string kPlace : kPlaces) {
    EXPECT_TRUE(ParseOk(Placed(kPlace, "$cast(x, 5)")));
    EXPECT_TRUE(ParseOk(Placed(kPlace, "k = $cast(x, 5)")));
  }
}

}  // namespace
