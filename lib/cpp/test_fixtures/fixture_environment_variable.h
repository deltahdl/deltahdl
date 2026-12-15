#pragma once

#include <stdlib.h>

#include <optional>
#include <string>
#include <utility>

class EnvironmentVariable {
 public:
  EnvironmentVariable(std::string name, const std::string& value)
      : name_(std::move(name)) {
    if (const char* held = getenv(name_.c_str())) before_ = held;
    setenv(name_.c_str(), value.c_str(), 1);
  }

  ~EnvironmentVariable() {
    if (before_.has_value()) {
      setenv(name_.c_str(), before_->c_str(), 1);
    } else {
      unsetenv(name_.c_str());
    }
  }

  EnvironmentVariable(const EnvironmentVariable&) = delete;
  EnvironmentVariable& operator=(const EnvironmentVariable&) = delete;

 private:
  std::string name_;
  std::optional<std::string> before_;
};
