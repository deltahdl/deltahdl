#pragma once

#include <string>
#include <vector>

#include "elaborator/design_scope_record.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"

namespace delta {

DesignScopeKind DefinitionKind(const RtlirModule& mod);

bool HoldsATopLevelModule(const RtlirDesign& design);

std::string GenerateBlockPath(std::string path, const HierPath& steps);

std::string ChildInstancePath(const std::string& path,
                              const RtlirModuleInst& child);

std::vector<DesignScope> DesignScopes(const RtlirDesign* design);

struct ScopeDeclaredVariables {
  std::string scope;
  std::string prefix;
  std::vector<std::string> names;
};
std::vector<ScopeDeclaredVariables> ModuleInstanceVariables(
    const RtlirDesign* design);

}  // namespace delta
