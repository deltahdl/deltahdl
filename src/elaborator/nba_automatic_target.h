#pragma once

#include <string_view>
#include <vector>

#include "common/diagnostic.h"

namespace delta {

struct CompilationUnit;
struct RtlirModule;

struct AutoVarRule {
  std::string_view variable;
  Subclause subclause;
};

constexpr AutoVarRule kAutomaticTaskVar{.variable = "automatic task variable",
                                        .subclause = Subclause("13.3.2")};
constexpr AutoVarRule kAutomaticVarInStaticScope{
    .variable = "automatic variable", .subclause = Subclause("6.21")};
constexpr AutoVarRule kAutomaticFunctionVar{.variable = "automatic variable",
                                            .subclause = Subclause("10.4.2")};

void ReportNbaAutomaticTargets(const CompilationUnit& unit,
                               const std::vector<RtlirModule*>& tops,
                               DiagEngine& diag);

}  // namespace delta
