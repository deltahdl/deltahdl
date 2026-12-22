#include "simulator/scan_input.h"

#include <cstddef>
#include <cstdio>

namespace delta {

int ScanInput::Look(size_t ahead) {
  while (more_ && at_ + ahead >= text_.size()) {
    const int kNext = std::fgetc(file_);
    more_ = kNext != EOF;
    if (more_) text_ += static_cast<char>(kNext);
  }
  if (at_ + ahead < text_.size())
    return static_cast<unsigned char>(text_[at_ + ahead]);
  if (ahead == 0) end_detected_ = true;
  return EOF;
}

void ScanInput::DropSpaces() {
  while (AtSpace()) Take();
}

void ScanInput::GiveBackUnread() {
  for (; text_.size() > at_; text_.pop_back())
    std::ungetc(static_cast<unsigned char>(text_.back()), file_);
}

}  // namespace delta
