#pragma once

#include <functional>
#include <vector>

namespace delta {

struct VpiControlRequests {
  int routines_running = 0;
  std::vector<std::function<void()>> on_return;
};

}  // namespace delta
