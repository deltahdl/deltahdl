#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string_view>

#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"

namespace delta {

struct RtlirModule;

struct ImplicitPortTarget {
  enum class Kind : uint8_t { kNone, kSignal, kConstant };

  Kind kind = Kind::kNone;
  std::size_t block_depth = 0;
  std::string_view stored = {};
  ConnectedSignalType type = {};

  [[nodiscard]] bool Found() const { return kind != Kind::kNone; }
};

struct ImplicitTargetScope {
  const RtlirModule& mod;
  const GenBlockPrefixes& blocks;
  const TypedefMap& typedefs;
  const std::function<std::optional<ImplicitPortTarget::Kind>(
      std::string_view, std::string_view)>& kind_in_package;
};

ImplicitPortTarget FindImplicitPortTarget(std::string_view name,
                                          const ImplicitTargetScope& scope,
                                          bool wildcard_counts);

}  // namespace delta
