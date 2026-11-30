#pragma once

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "common/source_mgr.h"

namespace delta {

class Subclause {
 public:
  explicit constexpr Subclause(std::string_view text) : text_(text) {}

  static constexpr Subclause None() { return Subclause(std::string_view()); }

  constexpr std::string_view Text() const { return text_; }

 private:
  std::string_view text_;
};

enum class DiagSeverity : uint8_t {
  kWarning,
  kError,
};

struct Diagnostic {
  DiagSeverity severity = DiagSeverity::kError;
  SourceLoc loc;
  std::string message;
  std::string subclause;
};

class DiagEngine {
 public:
  explicit DiagEngine(const SourceManager& src_mgr) : src_mgr_(src_mgr) {}
  virtual ~DiagEngine() = default;

  void Warning(SourceLoc loc, std::string msg, Subclause subclause);
  void Error(SourceLoc loc, std::string msg, Subclause subclause);
  void ErrorOnce(SourceLoc loc, std::string msg, Subclause subclause);

  virtual bool HasErrors() const { return error_count_ > 0; }
  virtual uint32_t ErrorCount() const { return error_count_; }

  virtual const std::vector<Diagnostic>& Diagnostics() const { return diags_; }

  const SourceManager& Sources() const { return src_mgr_; }

  void SetWarningsAsErrors(bool val) { warnings_as_errors_ = val; }

  void PushSuppress() { ++suppress_depth_; }
  void PopSuppress() { --suppress_depth_; }
  virtual uint32_t SuppressedErrorCount() const {
    return suppressed_error_count_;
  }
  virtual SourceLoc LastSuppressedErrorLoc() const {
    return last_suppressed_error_loc_;
  }

  void SetQuiet(bool val) { quiet_ = val; }

 private:
  void Emit(DiagSeverity sev, SourceLoc loc, std::string msg,
            Subclause subclause);

  const SourceManager& src_mgr_;
  std::vector<Diagnostic> diags_;
  uint32_t error_count_ = 0;
  bool warnings_as_errors_ = false;
  uint32_t suppress_depth_ = 0;
  uint32_t suppressed_error_count_ = 0;
  SourceLoc last_suppressed_error_loc_;
  bool quiet_ = false;
};

}  // namespace delta
