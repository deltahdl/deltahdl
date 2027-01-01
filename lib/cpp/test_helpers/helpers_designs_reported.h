#pragma once

#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

struct DesignReported {
  const char* design;
  const char* message;
  uint32_t line;
};

inline void ExpectEachReported(const char* clause,
                               std::initializer_list<DesignReported> designs) {
  for (const DesignReported& each : designs) {
    SCOPED_TRACE(each.design);
    ElabFixture f;
    ElaborateSrc(each.design, f);
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), each.message, each.line, clause));
  }
}
