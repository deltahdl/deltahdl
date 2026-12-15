#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <memory>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/diagnostic.h"

using namespace delta;

struct MissingReport {
  std::string message;
  uint32_t line = 0;
};

class ReadMarks {
 public:
  void MarkFirst(size_t count) { whole_ = std::max(whole_, count); }
  void Mark(size_t index) { single_.insert(index); }
  void NoteSearchInVain() { searched_in_vain_ = true; }
  void NoteSearchInVain(std::string_view message, uint32_t line) {
    missing_.push_back({.message = std::string(message), .line = line});
  }

  void StartSource(size_t index) {
    whole_ = std::min(whole_, index);
    single_.erase(single_.lower_bound(index), single_.end());
    sources_.insert(index);
  }

  bool Holds(size_t index) const {
    return index < whole_ || single_.contains(index);
  }
  bool SearchedInVain() const { return searched_in_vain_; }
  const std::vector<MissingReport>& MissingReports() const { return missing_; }
  size_t SourceOf(size_t index) const {
    return *std::prev(sources_.upper_bound(index));
  }

 private:
  size_t whole_ = 0;
  std::set<size_t> single_;
  std::set<size_t> sources_{0};
  bool searched_in_vain_ = false;
  std::vector<MissingReport> missing_;
};

class DiagnosticView {
 public:
  DiagnosticView(const std::vector<Diagnostic>& diags,
                 ReadMarks* marks = nullptr)
      : diags_(&diags), marks_(marks) {}
  DiagnosticView(const DiagEngine& engine)
      : DiagnosticView(engine.Diagnostics()) {}

  operator const std::vector<Diagnostic>&() const {
    NoteSearchInVain();
    return *diags_;
  }

  size_t size() const {
    MarkAll();
    return diags_->size();
  }
  bool empty() const { return size() == 0; }
  size_t ErrorCount() const {
    MarkAll();
    return static_cast<size_t>(std::ranges::count(*diags_, DiagSeverity::kError,
                                                  &Diagnostic::severity));
  }

  auto begin() const {
    NoteSearchInVain();
    return diags_->begin();
  }
  auto end() const { return diags_->end(); }

  const Diagnostic& operator[](size_t index) const {
    Mark(index);
    return (*diags_)[index];
  }
  const Diagnostic& First() const { return (*this)[0]; }
  const Diagnostic& Last() const { return (*this)[diags_->size() - 1]; }

  template <typename Matches>
  std::vector<size_t> Matching(Matches matches, size_t from = 0) const {
    std::vector<size_t> found = Marked(matches, from);
    if (found.empty()) NoteSearchInVain();
    return found;
  }

  template <typename Matches>
  bool HoldsReport(std::string_view message, uint32_t line,
                   Matches matches) const {
    if (!Marked(matches, 0).empty()) return true;
    if (marks_ != nullptr) marks_->NoteSearchInVain(message, line);
    return false;
  }

  std::string Listed() const {
    std::string listed;
    for (const Diagnostic& diag : *diags_) {
      listed +=
          diag.severity == DiagSeverity::kError ? "\n  error" : "\n  warning";
      listed += " at line " + std::to_string(diag.loc.line) + " under §";
      listed += diag.subclause.empty() ? "(none)" : diag.subclause;
      listed += ": " + diag.message;
    }
    return listed;
  }

  template <typename Matches>
  size_t Count(Matches matches) const {
    return Matching(matches).size();
  }

  template <typename Matches>
  bool Any(Matches matches) const {
    return !Matching(matches).empty();
  }

  template <typename Matches>
  const Diagnostic* Find(Matches matches, size_t from = 0) const {
    const std::vector<size_t> kFound = Matching(matches, from);
    return kFound.empty() ? nullptr : &(*diags_)[kFound.front()];
  }

  std::vector<const Diagnostic*> UnreadErrors() const {
    std::vector<const Diagnostic*> unread;
    for (size_t i = 0; i < diags_->size(); ++i) {
      const Diagnostic& diag = (*diags_)[i];
      if (diag.severity != DiagSeverity::kError) continue;
      if (marks_ == nullptr || !marks_->Holds(i)) unread.push_back(&diag);
    }
    return unread;
  }

  std::vector<const Diagnostic*> UnaccountedErrors() const {
    std::vector<const Diagnostic*> unread = UnreadErrors();
    if (marks_ == nullptr) return unread;
    std::erase_if(unread, [&](const Diagnostic* diag) {
      return IsKnownToTheCase(static_cast<size_t>(diag - diags_->data()));
    });
    return unread;
  }

 private:
  template <typename Matches>
  std::vector<size_t> Marked(Matches matches, size_t from) const {
    std::vector<size_t> found;
    for (size_t i = from; i < diags_->size(); ++i) {
      if (!matches((*diags_)[i])) continue;
      Mark(i);
      found.push_back(i);
    }
    return found;
  }
  bool IsKnownToTheCase(size_t unread) const {
    const size_t kSource = marks_->SourceOf(unread);
    const uint32_t kLine = (*diags_)[unread].loc.line;
    if (!MatchedError(kSource, [](const Diagnostic&) { return true; })) {
      return false;
    }
    const bool kLineIsKnown = MatchedError(
        kSource, [&](const Diagnostic& d) { return d.loc.line == kLine; });
    if (marks_->SearchedInVain() && !kLineIsKnown) return false;
    return std::ranges::all_of(
        marks_->MissingReports(), [&](const MissingReport& missing) {
          if (missing.line != kLine && kLineIsKnown) return true;
          return MatchedError(kSource, [&](const Diagnostic& d) {
            return d.message.find(missing.message) != std::string::npos &&
                   (missing.line != kLine || d.loc.line == kLine);
          });
        });
  }
  template <typename Matches>
  bool MatchedError(size_t source, Matches matches) const {
    for (size_t i = source; i < diags_->size(); ++i) {
      const Diagnostic& diag = (*diags_)[i];
      if (diag.severity == DiagSeverity::kError && marks_->Holds(i) &&
          marks_->SourceOf(i) == source && matches(diag)) {
        return true;
      }
    }
    return false;
  }
  void NoteSearchInVain() const {
    if (marks_ != nullptr) marks_->NoteSearchInVain();
  }
  void Mark(size_t index) const {
    if (marks_ != nullptr) marks_->Mark(index);
  }
  void MarkAll() const {
    if (marks_ != nullptr) marks_->MarkFirst(diags_->size());
  }

  const std::vector<Diagnostic>* diags_;
  ReadMarks* marks_;
};

class RecordedDiagnostics : public DiagnosticView {
 public:
  RecordedDiagnostics() : RecordedDiagnostics(std::vector<Diagnostic>()) {}
  RecordedDiagnostics(std::vector<Diagnostic> diags)
      : RecordedDiagnostics(
            std::make_shared<Record>(Record{std::move(diags), {}})) {}

 private:
  struct Record {
    std::vector<Diagnostic> diags;
    ReadMarks marks;
  };

  explicit RecordedDiagnostics(const std::shared_ptr<Record>& record)
      : DiagnosticView(record->diags, &record->marks), record_(record) {}

  std::shared_ptr<Record> record_;
};

inline const Diagnostic* FindMessage(const DiagnosticView& diags,
                                     std::string_view needle, size_t from = 0) {
  return diags.Find(
      [needle](const Diagnostic& diag) {
        return diag.message.find(needle) != std::string_view::npos;
      },
      from);
}
