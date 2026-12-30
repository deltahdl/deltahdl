#pragma once

#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"

struct ExpectedReport {
  uint32_t line;
  std::string_view message;
  std::string_view subclause;
};

inline void ExpectReports(const std::string& source,
                          std::initializer_list<ExpectedReport> reports) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f, "top");
  const DiagnosticView kDiags = f.diag.Diagnostics();
  for (const ExpectedReport& report : reports)
    EXPECT_TRUE(
        ReportedError(kDiags, report.message, report.line, report.subclause));
  EXPECT_EQ(f.diag.ErrorCount(), reports.size()) << ErrorsOf(kDiags);
}
