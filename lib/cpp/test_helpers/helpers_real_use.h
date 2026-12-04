#pragma once

#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

inline ::testing::AssertionResult RealUseReported(const std::string& src,
                                                  std::string_view marker,
                                                  std::string_view message) {
  ElabFixture f;
  ElaborateSrc(src, f);
  return ReportedError(f.diag.Diagnostics(), message, LineHolding(src, marker),
                       "6.12");
}

inline constexpr std::string_view kEdge = "edge event on real type is illegal";
inline constexpr std::string_view kBitSelect =
    "bit-select of a real variable is illegal";
inline constexpr std::string_view kPartSelect =
    "part-select of a real variable is illegal";
inline constexpr std::string_view kIndex = "real type used as index is illegal";
