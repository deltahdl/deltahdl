#pragma once

#include <unistd.h>

#include <cerrno>
#include <cstddef>
#include <cstdio>
#include <iostream>
#include <memory>
#include <string>
#include <thread>

class CapturedOutput {
 public:
  CapturedOutput(std::FILE* stream, int descriptor)
      : stream_(stream), descriptor_(descriptor) {
    Flush();
    int ends[2] = {-1, -1};
    if (pipe(ends) != 0) return;
    read_end_ = ends[0];
    saved_ = dup(descriptor_);
    dup2(ends[1], descriptor_);
    close(ends[1]);
    reader_ = std::thread([this] { Drain(); });
  }

  CapturedOutput(const CapturedOutput&) = delete;
  CapturedOutput& operator=(const CapturedOutput&) = delete;

  ~CapturedOutput() {
    if (reader_.joinable()) Finish();
  }

  std::string Finish() {
    if (!reader_.joinable()) return text_;
    Flush();
    dup2(saved_, descriptor_);
    close(saved_);
    reader_.join();
    close(read_end_);
    return text_;
  }

 private:
  void Flush() {
    std::cout.flush();
    std::cerr.flush();
    std::fflush(stream_);
  }

  void Drain() {
    char buffer[4096];
    for (;;) {
      const auto kRead = read(read_end_, buffer, sizeof buffer);
      if (kRead < 0 && errno == EINTR) continue;
      if (kRead <= 0) return;
      text_.append(buffer, static_cast<std::size_t>(kRead));
    }
  }

  std::FILE* stream_;
  int descriptor_;
  int read_end_ = -1;
  int saved_ = -1;
  std::thread reader_;
  std::string text_;
};

inline std::unique_ptr<CapturedOutput>& CapturedStdoutSlot() {
  static std::unique_ptr<CapturedOutput> slot;
  return slot;
}

inline std::unique_ptr<CapturedOutput>& CapturedStderrSlot() {
  static std::unique_ptr<CapturedOutput> slot;
  return slot;
}

inline void CaptureStdout() {
  CapturedStdoutSlot() =
      std::make_unique<CapturedOutput>(stdout, STDOUT_FILENO);
}

inline void CaptureStderr() {
  CapturedStderrSlot() =
      std::make_unique<CapturedOutput>(stderr, STDERR_FILENO);
}

inline std::string GetCapturedStdout() {
  std::string text = CapturedStdoutSlot()->Finish();
  CapturedStdoutSlot().reset();
  return text;
}

inline std::string GetCapturedStderr() {
  std::string text = CapturedStderrSlot()->Finish();
  CapturedStderrSlot().reset();
  return text;
}
