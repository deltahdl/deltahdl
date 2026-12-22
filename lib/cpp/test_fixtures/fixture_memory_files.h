#pragma once

#include <fcntl.h>
#include <gtest/gtest.h>
#include <stdio.h>
#include <unistd.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <string>
#include <utility>

#include "fixture_simulator.h"
#include "simulator/sim_context_file_tables.h"

class PipedText {
 public:
  PipedText() {
    EXPECT_EQ(pipe(ends_.data()), 0);
    EXPECT_EQ(fcntl(ends_[0], F_SETFL, O_NONBLOCK), 0);
  }

  PipedText(const PipedText&) = delete;
  PipedText& operator=(const PipedText&) = delete;

  ~PipedText() { close(ends_[0]); }

  std::FILE* Writer() const { return fdopen(ends_[1], "w"); }

  std::string Arrived() const {
    std::string text;
    std::array<char, 256> part{};
    auto got = read(ends_[0], part.data(), part.size());
    while (got > 0) {
      text.append(part.data(), static_cast<std::size_t>(got));
      got = read(ends_[0], part.data(), part.size());
    }
    return text;
  }

 private:
  std::array<int, 2> ends_{-1, -1};
};

struct MemoryFiles {
  std::deque<std::string> contents;
  std::deque<PipedText> written;
  SimFixture f;

  void Reads(uint32_t fd, std::string content) {
    std::string& held = contents.emplace_back(std::move(content));
    std::FILE* file = fmemopen(held.data(), held.size(), "r");
    ASSERT_NE(file, nullptr);
    f.ctx.FileTables().descriptors[fd] = file;
    f.ctx.FileTables().readable.insert(fd);
  }

  PipedText& Writes(uint32_t fd) {
    PipedText& text = written.emplace_back();
    f.ctx.FileTables().descriptors[fd] = text.Writer();
    return text;
  }

  PipedText& WritesChannel(std::size_t bit) {
    PipedText& text = written.emplace_back();
    f.ctx.FileTables().mcd_channels.at(bit) = text.Writer();
    return text;
  }
};

inline std::string RunReading(const std::string& content,
                              const std::string& declarations,
                              const std::string& body) {
  MemoryFiles files;
  files.Reads(0x80000003, content);
  return RunCapture(
      "module t;\n"
      "  integer fd = 32'h8000_0003;\n" +
          declarations + "  initial begin\n" + body +
          "  end\n"
          "endmodule\n",
      files.f);
}
