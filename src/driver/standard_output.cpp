#include "driver/standard_output.h"

#include <cerrno>
#include <cstdio>
#include <iostream>
#include <ostream>
#include <string>
#include <system_error>

namespace delta {

int StatusAfterOutput(int status, std::ostream& out, std::FILE* file) {
  out.flush();
  std::string reason;
  if (out.fail() || std::ferror(file) != 0) reason = "an earlier write failed";
  if (std::fflush(file) != 0) {
    reason = std::error_code(errno, std::generic_category()).message();
  }
  if (reason.empty()) return status;
  std::cerr << "error: standard output was not written in full: " << reason
            << "\n";
  return status == 0 ? 1 : status;
}

}  // namespace delta
