#pragma once

#include "elaborator/declaration_patterns.h"

namespace delta {

struct CompilationUnit;

void ReportClassSpecializationAssignments(const CompilationUnit& unit,
                                          const DeclPatternScope& patterns,
                                          const DeclPatternRules& rules);

}  // namespace delta
