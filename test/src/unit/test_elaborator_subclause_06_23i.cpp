#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_unlike_structures.h"

namespace {

std::string ChainOfTypes(std::string_view lifetime, int steps,
                         std::string_view second_operand) {
  std::string chain = std::format("  {}P v0;\n", lifetime);
  for (int i = 1; i <= steps; ++i) {
    chain += std::format(
        "  typedef type(v{0} + {2}) t{1}_t;\n  {3}t{1}_t v{1};\n", i - 1, i,
        second_operand.empty() ? std::format("v{}", i - 1)
                               : std::string(second_operand),
        lifetime);
  }
  return chain + std::format(
                     "  c_t #(t{0}_t) x = new;\n"
                     "  c_t #(t{0}_t) y = new;\n"
                     "  c_t #(logic [7:0]) z = new;\n",
                     steps);
}

std::string ModuleOfChainedTypes(std::string_view name, int steps,
                                 std::string_view second_operand) {
  return std::format(
      "module {};\n"
      "  parameter type P = logic [7:0];\n"
      "{}"
      "  initial begin\n"
      "    x.s = y.s;\n"
      "    x.s = z.s;\n"
      "  end\n"
      "endmodule\n",
      name, ChainOfTypes("", steps, second_operand));
}

std::string ClassOfChainedTypes(std::string_view name, int steps,
                                std::string_view second_operand) {
  return std::format(
      "class {} #(type P = logic [7:0]);\n"
      "{}"
      "endclass\n",
      name, ChainOfTypes("static ", steps, second_operand));
}

TEST(TypeOperatorOperandElaboration, TypesThatBuildOnEachOtherAreAllFollowed) {
  ExpectUnlikeStructuresAt(
      "class c_t #(type T = int);\n"
      "  typedef struct { int a; } s_t;\n"
      "  s_t s;\n"
      "endclass\n" +
          ModuleOfChainedTypes("m", 70, "1'b1") +
          ModuleOfChainedTypes("n", 40, "") +
          "module t;\n"
          "  m #(.P(logic [5:0])) i();\n"
          "  n #(.P(logic [5:0])) j();\n"
          "endmodule\n",
      {153, 244});
}

TEST(TypeOperatorOperandElaboration,
     TypesOfAClassThatBuildOnEachOtherAreAllFollowed) {
  ExpectUnlikeStructuresAt(
      "class c_t #(type T = int);\n"
      "  typedef struct { int a; } s_t;\n"
      "  s_t s;\n"
      "endclass\n" +
          ClassOfChainedTypes("m_t", 70, "1'b1") +
          ClassOfChainedTypes("n_t", 40, "") +
          "module t;\n"
          "  m_t #(logic [5:0]) i = new;\n"
          "  n_t #(logic [5:0]) j = new;\n"
          "  initial begin\n"
          "    i.x.s = i.y.s;\n"
          "    j.x.s = j.y.s;\n"
          "    i.x.s = i.z.s;\n"
          "    j.x.s = j.z.s;\n"
          "  end\n"
          "endmodule\n",
      {243, 244});
}

TEST(TypeOperatorOperandElaboration, ATypeThatLeadsBackToItselfEnds) {
  ElabFixture f;
  ElaborateSrc(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
module m;
  parameter type P = logic [7:0];
  P k;
  typedef type(w + k) w_t;
  w_t w;
  c_t #(type(w)) x = new;
  c_t #(type(w)) y = new;
  initial x.s = y.s;
endmodule
module t;
  m #(.P(logic [5:0])) i();
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "declaration of type 'w_t' does not precede this reference to it", 8,
      "6.18"));
}

}  // namespace
