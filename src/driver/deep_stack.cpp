#include "driver/deep_stack.h"

#include <pthread.h>
#if __has_include(<bits/pthreadtypes.h>)
#include <bits/pthreadtypes.h>
#endif

#include <cstddef>
#include <functional>
#include <iostream>
#include <system_error>

namespace delta {

namespace {

struct StackJob {
  const std::function<int()>& run;
  int status = 1;
};

void* RunStackJob(void* arg) {
  auto* job = static_cast<StackJob*>(arg);
  job->status = job->run();
  return nullptr;
}

}  // namespace

int RunOnStackOf(std::size_t stack_bytes, const std::function<int()>& run) {
  StackJob job{run, 1};
  pthread_attr_t attr;
  pthread_t thread{};
  const std::function<int()> kSteps[] = {
      [&] { return pthread_attr_init(&attr); },
      [&] { return pthread_attr_setstacksize(&attr, stack_bytes); },
      [&] { return pthread_create(&thread, &attr, RunStackJob, &job); },
      [&] { return pthread_attr_destroy(&attr); },
      [&] { return pthread_join(thread, nullptr); },
  };
  for (const auto& step : kSteps) {
    const int kError = step();
    if (kError == 0) continue;
    std::cerr << "error: cannot run the simulation on a stack of "
              << stack_bytes
              << " bytes: " << std::generic_category().message(kError)
              << " (error " << kError << ")\n";
    return 1;
  }
  return job.status;
}

}  // namespace delta
