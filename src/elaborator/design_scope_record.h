#pragma once

#include <cstdint>
#include <string>
#include <string_view>

#include "common/source_loc.h"
#include "common/types.h"

namespace delta {

enum class DesignScopeKind : uint8_t {
  kModule,
  kTask,
  kFunction,
  kNamedBlock,
  kInterface,
  kProgram,
  kChecker,
  kGenerateBlock,
};

struct DesignScope {
  std::string name;
  DesignScopeKind kind = DesignScopeKind::kModule;
  std::string_view definition;
  SourceRange source;
  TimeScale timescale;
};

bool IsModuleTaskFunctionOrNamedBlock(DesignScopeKind kind);

}  // namespace delta
