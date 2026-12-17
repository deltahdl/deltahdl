#pragma once

#include <cstdint>
#include <string>
#include <string_view>
#include <unordered_map>

namespace delta {

class UnitScopes {
 public:
  void SetInstanceUnit(std::string_view inst_prefix, int unit);
  bool Separate() const { return !units_.empty(); }
  int UnitOf(std::string_view inst_prefix) const;
  static std::string ScopeName(int unit);
  static bool IsUnitScope(std::string_view name);
  void SetConstants(
      const std::unordered_map<std::string_view, int64_t>* constants) {
    constants_ = constants;
  }
  const std::unordered_map<std::string_view, int64_t>* Constants() const {
    return constants_;
  }

 private:
  std::unordered_map<std::string, int> units_;
  const std::unordered_map<std::string_view, int64_t>* constants_ = nullptr;
};

}  // namespace delta
