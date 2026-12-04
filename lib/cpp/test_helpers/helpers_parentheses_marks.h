#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

inline constexpr std::string_view kParentheses = "^";

inline std::string WithParenthesesAs(std::string source,
                                     std::string_view written) {
  for (std::size_t at = source.find(kParentheses); at != std::string::npos;
       at = source.find(kParentheses, at)) {
    source.replace(at, kParentheses.size(), written);
  }
  return source;
}

inline void ExpectEachMarkReported(const std::string& source,
                                   std::string_view message,
                                   std::string_view subclause) {
  ElabFixture kept;
  ElaborateSrc(WithParenthesesAs(source, "()"), kept);
  EXPECT_FALSE(kept.diag.HasErrors());
  ElabFixture omitted;
  ElaborateSrc(WithParenthesesAs(source, ""), omitted);
  const std::vector<uint32_t> kLines = LinesHolding(source, kParentheses);
  EXPECT_EQ(omitted.diag.ErrorCount(), kLines.size());
  for (uint32_t line : kLines) {
    EXPECT_TRUE(
        ReportedError(omitted.diag.Diagnostics(), message, line, subclause))
        << line;
  }
}
