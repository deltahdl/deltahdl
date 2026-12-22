#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_elaborator.h"
#include "helpers_param_value.h"

using namespace delta;

namespace {

struct AssignCase {
  const char* compound;
  const char* written_out;
  int64_t value;
};

std::string ModuleFor(const AssignCase& c, const std::string& local,
                      const std::string& result) {
  std::string src = "module m;\n";
  src += "  function automatic int f();\n";
  src += "    " + local + "\n";
  src += "    " + std::string(c.compound) + "\n";
  src += "    return " + result + ";\n";
  src += "  endfunction\n";
  src += "  function automatic int g();\n";
  src += "    " + local + "\n";
  src += "    " + std::string(c.written_out) + "\n";
  src += "    return " + result + ";\n";
  src += "  endfunction\n";
  src += "  localparam int P = f();\n";
  src += "  localparam int Q = g();\n";
  src += "endmodule\n";
  return src;
}

void ExpectBothGive(const AssignCase& c, const std::string& local,
                    const std::string& result) {
  ElabFixture f;
  auto* design = ElaborateSrc(ModuleFor(c, local, result), f);
  ASSERT_NE(design, nullptr) << c.compound;
  EXPECT_FALSE(f.has_errors) << c.compound;
  EXPECT_EQ(ParamValue(design, "P"), c.value) << c.compound;
  EXPECT_EQ(ParamValue(design, "Q"), c.value) << c.written_out;
}

TEST(AssignmentOperatorElaboration, EveryOperatorOnAnIntegralLocalFolds) {
  const AssignCase kCases[] = {
      {"n += 4;", "n = n + 4;", 17},       {"n -= 4;", "n = n - 4;", 9},
      {"n *= 3;", "n = n * 3;", 39},       {"n /= 4;", "n = n / 4;", 3},
      {"n %= 4;", "n = n % 4;", 1},        {"n &= 6;", "n = n & 6;", 4},
      {"n |= 2;", "n = n | 2;", 15},       {"n ^= 7;", "n = n ^ 7;", 10},
      {"n <<= 2;", "n = n << 2;", 52},     {"n >>= 2;", "n = n >> 2;", 3},
      {"n <<<= 1;", "n = n <<< 1;", 26},   {"n >>>= 1;", "n = n >>> 1;", 6},
      {"n *= 4'd3;", "n = n * 4'd3;", 39}, {"n /= 4'd4;", "n = n / 4'd4;", 3},
      {"n %= 4'd4;", "n = n % 4'd4;", 1},
  };
  for (const auto& c : kCases) ExpectBothGive(c, "int n = 13;", "n");
}

TEST(AssignmentOperatorElaboration, ARightOperandOver64BitsFolds) {
  const AssignCase kCases[] = {
      {"n %= 128'h1_0000_0000_0000_0000;",
       "n = n % 128'h1_0000_0000_0000_0000;", 13},
      {"n /= 128'h1_0000_0000_0000_0002;",
       "n = n / 128'h1_0000_0000_0000_0002;", 0},
      {"n += 128'h1_0000_0000_0000_0002;",
       "n = n + 128'h1_0000_0000_0000_0002;", 15},
      {"n &= 128'h1_0000_0000_0000_0006;",
       "n = n & 128'h1_0000_0000_0000_0006;", 4},
  };
  for (const auto& c : kCases) ExpectBothGive(c, "int n = 13;", "n");
}

TEST(AssignmentOperatorElaboration, ARealLocalKeepsItsFraction) {
  const AssignCase kCases[] = {
      {"x += 2.0;", "x = x + 2.0;", 14},  {"x += 2;", "x = x + 2;", 14},
      {"x -= 0.25;", "x = x - 0.25;", 5}, {"x *= 3;", "x = x * 3;", 18},
      {"x /= 2;", "x = x / 2;", 3},
  };
  for (const auto& c : kCases) ExpectBothGive(c, "real x = 1.5;", "x * 4");
}

TEST(AssignmentOperatorElaboration, ARealRightOperandRoundsIntoAnInteger) {
  const AssignCase kCases[] = {
      {"n += 1.5;", "n = n + 1.5;", 15},
      {"n -= 1.5;", "n = n - 1.5;", 12},
      {"n *= 0.5;", "n = n * 0.5;", 7},
      {"n /= 2.0;", "n = n / 2.0;", 7},
  };
  for (const auto& c : kCases) ExpectBothGive(c, "int n = 13;", "n");
}

}  // namespace
