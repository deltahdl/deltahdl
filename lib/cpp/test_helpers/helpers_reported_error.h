#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "helpers_diagnostic_view.h"

using namespace delta;

inline uint32_t LineHolding(std::string_view where, std::string_view what) {
  size_t at = where.find(what);
  if (at == std::string_view::npos) {
    ADD_FAILURE() << "no line holds \"" << what << "\" in:\n" << where;
    return 0;
  }
  uint32_t line = 1;
  for (size_t i = 0; i < at; ++i) {
    if (where[i] == '\n') ++line;
  }
  return line;
}

inline std::vector<uint32_t> LinesWith(std::string_view where,
                                       std::string_view what) {
  std::vector<uint32_t> lines;
  for (size_t at = where.find(what); at != std::string_view::npos;
       at = where.find(what, at + 1)) {
    uint32_t line = 1;
    for (size_t i = 0; i < at; ++i) {
      if (where[i] == '\n') ++line;
    }
    lines.push_back(line);
  }
  return lines;
}

inline std::vector<uint32_t> LinesHolding(std::string_view where,
                                          std::string_view what) {
  std::vector<uint32_t> lines = LinesWith(where, what);
  EXPECT_FALSE(lines.empty()) << "no line holds \"" << what << "\" in:\n"
                              << where;
  return lines;
}

struct MarkedLines {
  std::vector<uint32_t> reported;
  std::vector<uint32_t> accepted;
};

inline MarkedLines LinesMarked(std::string_view where,
                               std::string_view reported,
                               std::string_view accepted) {
  MarkedLines lines{.reported = LinesWith(where, reported),
                    .accepted = LinesWith(where, accepted)};
  EXPECT_FALSE(lines.reported.empty() && lines.accepted.empty())
      << "no line holds \"" << reported << "\" or \"" << accepted << "\" in:\n"
      << where;
  return lines;
}

inline std::string ErrorsOf(const DiagnosticView& diags) {
  std::string out;
  for (const size_t kIndex : diags.Matching([](const Diagnostic& diag) {
         return diag.severity == DiagSeverity::kError;
       })) {
    out += std::to_string(diags[kIndex].loc.line);
    out += ": ";
    out += diags[kIndex].message;
    out += '\n';
  }
  return out;
}

inline ::testing::AssertionResult ReportedAt(const DiagnosticView& diags,
                                             DiagSeverity severity,
                                             std::string_view message,
                                             uint32_t line,
                                             std::string_view subclause) {
  if (diags.HoldsReport(message, line, [&](const Diagnostic& diag) {
        return diag.severity == severity &&
               diag.message.find(message) != std::string::npos &&
               diag.loc.line == line && diag.subclause == subclause;
      })) {
    return ::testing::AssertionSuccess();
  }
  const char* what = severity == DiagSeverity::kError ? "error" : "warning";
  const std::string kListed = diags.Listed();
  return ::testing::AssertionFailure()
         << "no " << what << " containing \"" << message << "\" stands at line "
         << line << " under §" << subclause << "; the run reported"
         << (kListed.empty() ? " nothing" : kListed);
}

inline ::testing::AssertionResult ReportedError(const DiagnosticView& diags,
                                                std::string_view message,
                                                uint32_t line,
                                                std::string_view subclause) {
  return ReportedAt(diags, DiagSeverity::kError, message, line, subclause);
}

inline bool ErrorOnLine(const DiagnosticView& diags, uint32_t line) {
  return diags.Any([line](const Diagnostic& diag) {
    return diag.severity == DiagSeverity::kError && diag.loc.line == line;
  });
}

inline void ExpectErrorsOn(const DiagnosticView& diags,
                           std::string_view message,
                           std::initializer_list<uint32_t> lines,
                           std::string_view subclause) {
  for (uint32_t line : lines) {
    EXPECT_TRUE(ReportedError(diags, message, line, subclause)) << line;
  }
}

inline void ExpectNoErrorOn(const DiagnosticView& diags,
                            std::initializer_list<uint32_t> lines) {
  for (uint32_t line : lines) EXPECT_FALSE(ErrorOnLine(diags, line)) << line;
}

inline ::testing::AssertionResult ReportedWarning(const DiagnosticView& diags,
                                                  std::string_view message,
                                                  uint32_t line,
                                                  std::string_view subclause) {
  return ReportedAt(diags, DiagSeverity::kWarning, message, line, subclause);
}

inline uint32_t WarningCount(const DiagEngine& diag) {
  uint32_t count = 0;
  for (const auto& d : diag.Diagnostics()) {
    if (d.severity == DiagSeverity::kWarning) ++count;
  }
  return count;
}
