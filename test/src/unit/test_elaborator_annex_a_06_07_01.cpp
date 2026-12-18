#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(PatternElaboration, AnArrayPatternIndexKeyIsAConstantExpression) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  parameter int P = 1;\n"
      "  localparam int Q = 2;\n"
      "  int i = 1;\n"
      "  int a [0:2];\n"
      "  int c [0:2] = '{i: 5, default: 0};\n"
      "  initial begin\n"
      "    a = '{0: 1, i + 1: 2, default: 0};\n"
      "    a = '{P: 5, Q: 6, int: 0};\n"
      "    a = '{0: 1, P + 1: 2, default: 0};\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {6u, 8u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "an array pattern's index key is a constant "
                              "expression, which names no variable",
                              line, "A.6.7.1"))
        << "line " << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

constexpr const char* kBodiesKeyedByAVariable[] = {
    "module t;\n  int a [2];\n  initial begin\n    int k;\n"
    "    a = '{k: 1, default: 0};\n  end\nendmodule\n",
    "function automatic void f(int k);\n  int a [2];\n"
    "  a = '{k: 1, default: 0};\nendfunction\n",
    "class C;\n  int k;\n  int a [2];\n  function void f();\n"
    "    a = '{k: 1, default: 0};\n  endfunction\nendclass\n",
    "package pk;\n  function automatic void f();\n    int k;\n"
    "    int a [2];\n    a = '{k: 1, default: 0};\n  endfunction\n"
    "endpackage\n",
    "module t;\n  int a [2];\n  if (1) begin : g\n    initial begin\n"
    "      int k;\n      a = '{k: 1, default: 0};\n    end\n  end\n"
    "endmodule\n",
};

TEST(PatternElaboration, AnIndexKeyNamesNoVariableOfTheBodyItSitsIn) {
  for (const std::string kSrc : kBodiesKeyedByAVariable) {
    ElabFixture f;
    Elaborate(kSrc, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "an array pattern's index key is a constant "
                              "expression, which names no variable",
                              LineHolding(kSrc, "'{k"), "A.6.7.1"))
        << kSrc;
  }
}

TEST(PatternElaboration, ABlockLocalConstantIsAnIndexKey) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  int a [2];\n"
      "  initial begin\n"
      "    localparam int k = 1;\n"
      "    a = '{k: 1, default: 0};\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
