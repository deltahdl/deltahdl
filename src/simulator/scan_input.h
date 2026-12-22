#pragma once

#include <cstddef>
#include <cstdio>
#include <string>
#include <string_view>
#include <utility>

namespace delta {

class ScanInput {
 public:
  explicit ScanInput(std::string text)
      : text_(std::move(text)), spaces_("\0 \t\n\f", 5) {}
  explicit ScanInput(std::FILE* file)
      : file_(file), more_(true), spaces_(" \t\n\f") {}

  int Look(size_t ahead = 0);
  char Take() { return text_[at_++]; }
  bool IsSpace(char c) const {
    return spaces_.find(c) != std::string_view::npos;
  }
  bool AtSpace() { return IsSpace(static_cast<char>(Look())); }
  void DropSpaces();
  bool EndDetected() const { return end_detected_; }
  void GiveBackUnread();

 private:
  std::string text_;
  std::FILE* file_ = nullptr;
  bool more_ = false;
  std::string_view spaces_;
  size_t at_ = 0;
  bool end_detected_ = false;
};

}  // namespace delta
