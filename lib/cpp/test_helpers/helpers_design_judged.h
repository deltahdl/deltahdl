#pragma once

#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

inline void ExpectDesignAccepted(const std::string& src) {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

inline void ExpectOnlyError(const std::string& src, const char* report,
                            uint32_t line, const char* subclause) {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), report, line, subclause));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}
