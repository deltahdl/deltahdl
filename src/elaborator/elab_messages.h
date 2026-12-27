#pragma once

#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

#include "common/types.h"

namespace delta {

struct Expr;
struct RtlirModule;

struct ElabTaskArg {
  const Expr* written = nullptr;
  std::optional<Logic4Vec> value;
};

struct ElabMessage {
  const Expr* call = nullptr;
  std::string below;
  std::string library_cell;
  int time_order = 0;
  int precision_order = 0;
  std::vector<ElabTaskArg> args;
  std::string text_without_scope = {};
};

using ElabMessages =
    std::unordered_map<const RtlirModule*, std::vector<ElabMessage>>;

}  // namespace delta
