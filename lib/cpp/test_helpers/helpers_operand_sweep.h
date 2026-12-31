#pragma once

#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <functional>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

inline void ExpectInputSweep(
    std::string_view items, std::string_view inputs, uint64_t values,
    const std::function<uint64_t(uint64_t)>& expected) {
  const std::string kSource = std::format(
      "module t;\n"
      "{}"
      "  initial\n"
      "    for (int swept = 0; swept < {}; swept++) begin\n"
      "      {} = swept;\n"
      "      #1 $display(\"%0d %0h\", swept, y);\n"
      "    end\n"
      "endmodule\n",
      items, values, inputs);
  SCOPED_TRACE(kSource);
  std::string lines;
  for (uint64_t value = 0; value < values; ++value) {
    lines += std::format("{} {:x}\n", value, expected(value));
  }
  SimFixture f;
  EXPECT_EQ(RunCapture(kSource, f), lines);
}

inline void ExpectAssignSweepTo(std::string_view target,
                                std::string_view operands, std::string_view rhs,
                                uint64_t b_values,
                                uint64_t (*expected)(uint64_t a, uint64_t b)) {
  ExpectInputSweep(
      std::format("  {};\n  {};\n  assign y = {};\n", operands, target, rhs),
      "{b, a}", 16 * b_values,
      [expected](uint64_t v) { return expected(v & 0xFU, v >> 4U); });
}

inline void ExpectAssignSweep(std::string_view operands, std::string_view rhs,
                              uint64_t b_values,
                              uint64_t (*expected)(uint64_t a, uint64_t b)) {
  ExpectAssignSweepTo("logic [3:0] y", operands, rhs, b_values, expected);
}
