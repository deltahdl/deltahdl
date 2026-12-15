#include "common/whole_file.h"

#include <array>
#include <cerrno>
#include <cstddef>
#include <cstdio>
#include <string>
#include <string_view>
#include <system_error>

namespace delta {

namespace {

constexpr std::size_t kChunkBytes = std::size_t{1} << 16U;

std::string LastError() {
  return std::error_code(errno, std::generic_category()).message();
}

}  // namespace

std::string WholeFile::Failure(std::string_view named) const {
  return "cannot " + failed_step + " " + std::string(named) + ": " + reason;
}

WholeFile ReadWholeFile(const std::string& path) {
  WholeFile file;
  std::FILE* in = std::fopen(path.c_str(), "rb");
  if (in == nullptr) {
    file.reason = LastError();
    file.failed_step = "open";
    return file;
  }
  std::array<char, kChunkBytes> chunk{};
  for (std::size_t got = 1; got != 0;) {
    got = std::fread(chunk.data(), 1, chunk.size(), in);
    if (std::ferror(in) != 0) {
      file.reason = LastError();
      file.failed_step = "read";
      file.text.clear();
      break;
    }
    file.text.append(chunk.data(), got);
  }
  std::fclose(in);
  return file;
}

}  // namespace delta
