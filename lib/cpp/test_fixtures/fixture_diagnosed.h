#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "helpers_diagnostic_view.h"

using namespace delta;

class ReadTrackedDiagEngine {
 public:
  explicit ReadTrackedDiagEngine(const SourceManager& src_mgr)
      : engine_(src_mgr) {}

  operator DiagEngine&() { return engine_; }
  operator const DiagEngine&() const { return engine_; }
  operator DiagnosticView() const { return Diagnostics(); }

  DiagEngine& Engine() { return engine_; }
  const DiagEngine& Engine() const { return engine_; }

  bool HasErrors() const {
    MarkFirst(ReportCount());
    return engine_.HasErrors();
  }
  uint32_t ErrorCount() const {
    MarkFirst(ReportCount());
    return engine_.ErrorCount();
  }
  DiagnosticView Diagnostics() const {
    return {engine_.Diagnostics(), &marks_};
  }

  DiagnosticView ViewOf(const std::vector<Diagnostic>& same_reports) const {
    return {same_reports, &marks_};
  }

  size_t ReportCount() const { return engine_.Diagnostics().size(); }
  void MarkFirst(size_t count) const { marks_.MarkFirst(count); }
  void StartSource(size_t index) const { marks_.StartSource(index); }

 private:
  DiagEngine engine_;
  mutable ReadMarks marks_;
};

inline constexpr std::string_view kReadingRemedy =
    "match each error by its message, or read has_errors or the error count, "
    "after the source is compiled";

inline void ReportUnreadErrors(const std::vector<const Diagnostic*>& unread,
                               std::string_view source) {
  testing::Message report;
  report << "the source drew an error the case never read, so whatever it "
            "looked for and did not find may be absent because nothing was "
            "compiled; "
         << kReadingRemedy << ":\n";
  for (const Diagnostic* diag : unread) {
    report << "  line " << diag->loc.line << ": " << diag->message << "\n";
  }
  ADD_FAILURE() << report << source;
}

class GuardedDiagEngine : public ReadTrackedDiagEngine {
 public:
  explicit GuardedDiagEngine(const SourceManager& src_mgr)
      : ReadTrackedDiagEngine(src_mgr) {}
  GuardedDiagEngine(const GuardedDiagEngine&) = delete;
  GuardedDiagEngine& operator=(const GuardedDiagEngine&) = delete;

  ~GuardedDiagEngine() {
    const std::vector<const Diagnostic*> kUnread =
        Diagnostics().UnaccountedErrors();
    if (kUnread.empty()) return;
    ReportUnreadErrors(
        kUnread, Engine().Sources().FileContent(kUnread.front()->loc.file_id));
  }
};

inline std::string NoDesignReport(const DiagnosticView& diags,
                                  std::string_view source) {
  std::string report = "the source gave no design to run, and drew:\n";
  for (const Diagnostic& diag : diags) {
    report +=
        "  line " + std::to_string(diag.loc.line) + ": " + diag.message + "\n";
  }
  return report.append(source);
}

class HandedOverDiagnostics : public RecordedDiagnostics {
 public:
  HandedOverDiagnostics(const ReadTrackedDiagEngine& diag,
                        std::string_view source)
      : RecordedDiagnostics(diag.Engine().Diagnostics()), source_(source) {
    diag.MarkFirst(diag.ReportCount());
  }
  HandedOverDiagnostics(const HandedOverDiagnostics&) = delete;
  HandedOverDiagnostics& operator=(const HandedOverDiagnostics&) = delete;

  ~HandedOverDiagnostics() {
    const std::vector<const Diagnostic*> kUnread = UnaccountedErrors();
    if (!kUnread.empty()) ReportUnreadErrors(kUnread, source_);
  }

 private:
  std::string source_;
};

class Diagnosed {
 public:
  explicit Diagnosed(const ReadTrackedDiagEngine& diag) : diag_(&diag) {}

  Diagnosed(Diagnosed&& other) noexcept
      : diag_(other.diag_),
        errors_(other.errors_),
        handed_over_(other.handed_over_),
        excused_(other.excused_),
        source_(std::move(other.source_)) {
    other.excused_ = true;
  }
  Diagnosed(const Diagnosed&) = delete;
  Diagnosed& operator=(const Diagnosed&) = delete;
  Diagnosed& operator=(Diagnosed&&) = delete;

  ~Diagnosed() {
    if (excused_) return;
    const std::vector<const Diagnostic*> kUnread =
        diag_->Diagnostics().UnaccountedErrors();
    if (!kUnread.empty()) ReportUnreadErrors(kUnread, source_);
  }

  void Record(std::string_view source) {
    HandOver(diag_->Engine().HasErrors());
    source_ = source;
  }

  Diagnosed& operator=(bool errors) {
    HandOver(errors);
    source_.clear();
    return *this;
  }

  void Excuse() { excused_ = true; }

  operator bool() const {
    diag_->MarkFirst(handed_over_);
    return errors_;
  }

 private:
  void HandOver(bool errors) {
    errors_ = errors;
    diag_->StartSource(handed_over_);
    handed_over_ = diag_->ReportCount();
  }

  const ReadTrackedDiagEngine* diag_;
  bool errors_ = false;
  size_t handed_over_ = 0;
  bool excused_ = false;
  std::string source_;
};
