#pragma once

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>

#include "common/diagnostic.h"
#include "elaborator/rtlir.h"
#include "parser/ast_module.h"

namespace delta {

void ValidateProcess(RtlirProcessKind kind, ModuleItem* item,
                     const RtlirProcess& proc, DiagEngine& diag,
                     const std::unordered_set<std::string>& task_names);

struct TrailingSelect {
  std::string_view base;
  int64_t low;
  int64_t high;
};

std::optional<TrailingSelect> SplitTrailingSelect(std::string_view p);

bool PrefixesOverlap(const std::string& a, const std::string& b);

}  // namespace delta
