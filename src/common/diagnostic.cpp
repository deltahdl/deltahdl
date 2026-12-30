#include "common/diagnostic.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <iostream>
#include <string>
#include <tuple>
#include <utility>

#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "common/type_name_marks.h"

namespace delta {

static std::string WithNamesAsWritten(std::string msg) {
  std::size_t mark = msg.find_first_of(kTypeNameMarks);
  while (mark != std::string::npos) {
    msg.erase(mark, msg.find_first_not_of("0123456789", mark + 1) - mark);
    mark = msg.find_first_of(kTypeNameMarks, mark);
  }
  return msg;
}

static const char* SeverityLabel(DiagSeverity sev) {
  return sev == DiagSeverity::kWarning ? "warning" : "error";
}

static void PrintDiagnostic(const SourceManager& src_mgr, const Diagnostic& d) {
  auto subclause_str =
      d.subclause.empty() ? std::string() : std::format(" (§{})", d.subclause);
  std::cerr << std::format("{}: {}: {}{}\n", src_mgr.FormatLoc(d.loc),
                           SeverityLabel(d.severity), d.message, subclause_str);

  auto line_text = src_mgr.GetLineText(d.loc);
  if (line_text.empty()) return;
  std::cerr << "  " << line_text << "\n";
  if (d.loc.column > 0) {
    std::cerr << "  " << std::string(d.loc.column - 1, ' ') << "^\n";
  }
}

void DiagEngine::Warning(SourceLoc loc, std::string msg, Subclause subclause) {
  if (warnings_as_errors_) {
    Emit(DiagSeverity::kError, loc, std::move(msg), subclause);
    return;
  }
  Emit(DiagSeverity::kWarning, loc, std::move(msg), subclause);
}

void DiagEngine::Error(SourceLoc loc, std::string msg, Subclause subclause) {
  Emit(DiagSeverity::kError, loc, std::move(msg), subclause);
}

void DiagEngine::ErrorOnce(SourceLoc loc, std::string msg,
                           Subclause subclause) {
  msg = WithNamesAsWritten(std::move(msg));
  bool fresh = std::ranges::none_of(diags_, [&](const Diagnostic& d) {
    return std::tie(d.loc.line, d.message) == std::tie(loc.line, msg);
  });
  if (fresh) Error(loc, std::move(msg), subclause);
}

void DiagEngine::Emit(DiagSeverity sev, SourceLoc loc, std::string msg,
                      Subclause subclause) {
  if (suppress_depth_ > 0) {
    if (sev == DiagSeverity::kError) {
      ++suppressed_error_count_;
      last_suppressed_error_loc_ = loc;
    }
    return;
  }
  if (sev == DiagSeverity::kError) ++error_count_;
  diags_.push_back({sev, loc, WithNamesAsWritten(std::move(msg)),
                    std::string(subclause.Text())});
  if (!quiet_) PrintDiagnostic(src_mgr_, diags_.back());
}

}  // namespace delta
