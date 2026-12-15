#pragma once

#include <cstdio>
#include <ostream>

namespace delta {

int StatusAfterOutput(int status, std::ostream& out, std::FILE* file);

}  // namespace delta
