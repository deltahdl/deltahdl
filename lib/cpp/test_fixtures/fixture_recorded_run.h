#pragma once

#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_diagnostic_view.h"

using namespace delta;

template <typename T>
class Watched {
 public:
  Watched() = default;
  Watched(Watched&& other) noexcept
      : value_(std::move(other.value_)), read_(other.read_) {
    other.read_ = true;
  }
  Watched& operator=(Watched&& other) noexcept {
    value_ = std::move(other.value_);
    read_ = other.read_;
    other.read_ = true;
    return *this;
  }
  Watched(const Watched&) = delete;
  Watched& operator=(const Watched&) = delete;
  ~Watched() = default;

  Watched& operator=(T value) {
    value_ = std::move(value);
    read_ = false;
    return *this;
  }

  operator const T&() const {
    read_ = true;
    return value_;
  }

  void Excuse() { read_ = true; }

  bool WasRead() const { return read_; }
  const T& Peek() const { return value_; }

 private:
  T value_{};
  mutable bool read_ = false;
};

struct RecordedRun {
  SourceManager mgr;
  Watched<bool> has_errors;
  RecordedDiagnostics diags;

  RecordedRun() = default;
  RecordedRun(RecordedRun&&) noexcept = default;
  RecordedRun& operator=(RecordedRun&&) noexcept = default;
  RecordedRun(const RecordedRun&) = delete;
  RecordedRun& operator=(const RecordedRun&) = delete;

  ~RecordedRun() {
    if (!has_errors.Peek() || has_errors.WasRead()) return;
    const std::vector<const Diagnostic*> kUnread = diags.UnaccountedErrors();
    if (kUnread.empty() && diags.ErrorCount() > 0) return;
    ReportUnreadErrors(kUnread, mgr.FileContent(1));
  }
};

inline void RecordDiagnostics(const DiagEngine& diag, RecordedRun& result) {
  result.has_errors = diag.HasErrors();
  result.diags = diag.Diagnostics();
}
