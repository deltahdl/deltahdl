#pragma once

#include <string>
#include <vector>

#include "elaborator/design_scope_record.h"
#include "elaborator/rtlir.h"

namespace delta {

DesignScopeKind DefinitionKind(const RtlirModule& mod);

std::vector<DesignScope> DesignScopes(const RtlirDesign* design);

struct ScopeDeclaredVariables {
  std::string scope;
  std::string prefix;
  std::vector<std::string> names;
};
std::vector<ScopeDeclaredVariables> ModuleInstanceVariables(
    const RtlirDesign* design);

}  // namespace delta
