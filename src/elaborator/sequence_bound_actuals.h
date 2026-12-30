#pragma once

#include <unordered_set>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/rtlir_scopes.h"

namespace delta {

class DiagEngine;
class PropertyRegistry;
struct CompilationUnit;
struct Expr;
struct ModuleItem;
struct RtlirModule;

using VaryingDefaults = std::unordered_set<const Expr*>;

struct BoundActualScope {
  const RtlirModule& mod;
  const GenBlockPrefixes& blocks;
  const ScopeMap& constants;
};

bool IsConstantAtSite(const Expr* actual, const BoundActualScope& scope);

void RecordUnitVaryingDefaults(const CompilationUnit& unit,
                               const ScopeMap& constants,
                               VaryingDefaults& varying);

void RecordVaryingDefaults(const std::vector<ModuleItem*>& items,
                           const BoundActualScope& scope,
                           VaryingDefaults& varying);

void ReportVaryingBoundActuals(const std::vector<ModuleItem*>& items,
                               const BoundActualScope& scope,
                               const PropertyRegistry& registry,
                               const VaryingDefaults& varying,
                               DiagEngine& diag);

}  // namespace delta
