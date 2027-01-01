#pragma once

#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

inline void ExpectUnlikeStructuresAt(const std::string& source,
                                     const std::vector<uint32_t>& lines,
                                     uint32_t of_two_instances = 0) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f, "t");
  EXPECT_EQ(f.diag.ErrorCount(),
            lines.size() + (of_two_instances == 0 ? 0U : 1U));
  for (const uint32_t kLine : lines) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "assignment between non-equivalent aggregate types", kLine, "6.22.2"))
        << kLine;
  }
  EXPECT_TRUE(of_two_instances == 0 ||
              ReportedError(f.diag.Diagnostics(),
                            "have types the instances 'i' and 'j' each declare",
                            of_two_instances, "6.22"));
}
