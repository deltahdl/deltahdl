#pragma once

#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

#include "common/types.h"
#include "elaborator/rtlir_enum_member.h"

namespace delta {

struct Expr;
struct PackageDecl;
struct RtlirModule;

struct ConstFuncHome {
  const RtlirModule* module = nullptr;
  const PackageDecl* package = nullptr;
  std::string scope;
  TimeScale scale;
};

struct ElabTaskArg {
  const Expr* written = nullptr;
  std::optional<Logic4Vec> value;
  std::vector<RtlirEnumMember> enumeration = {};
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
