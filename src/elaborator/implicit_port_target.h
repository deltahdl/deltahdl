#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string_view>
#include <vector>

#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"

namespace delta {

struct RtlirModule;

struct ImplicitPortTarget {
  enum class Kind : uint8_t { kNone, kSignal, kConstant, kAssertionItem };

  Kind kind = Kind::kNone;
  std::size_t block_depth = 0;
  std::string_view stored = {};
  std::string_view package = {};
  ConnectedSignalType type = {};

  [[nodiscard]] bool Found() const { return kind != Kind::kNone; }
};

enum class ImportsSeen : uint8_t { kAll, kClaimed, kClaimedByTheTarget };

struct ImplicitTargetScope {
  const RtlirModule& mod;
  const GenBlockPrefixes& blocks;
  const TypedefMap& typedefs;
  const std::vector<std::string_view>& procedure_locals;
  const std::function<std::optional<ImplicitPortTarget::Kind>(
      std::string_view, std::string_view)>& kind_in_package;
  const std::function<bool(std::size_t)>& wildcard_counts_at;
  bool takes_assertion_items;
  bool sees_the_unit;
};

ImplicitPortTarget FindImplicitPortTarget(std::string_view name,
                                          const ImplicitTargetScope& scope);

}  // namespace delta
