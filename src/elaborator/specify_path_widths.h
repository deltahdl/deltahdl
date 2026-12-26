#pragma once

#include <cstdint>
#include <optional>

#include "elaborator/const_eval.h"

namespace delta {

class DiagEngine;
class SpecifyConstants;
struct ExprTypeScope;
struct RtlirModule;
struct SpecifyPathDecl;
struct SpecifyTerminal;

struct BitSpan {
  int64_t low = 0;
  int64_t high = 0;
};

std::optional<BitSpan> SelectedSpan(const SpecifyTerminal& t,
                                    const SpecifyConstants& constants);

bool IsSimplePath(const SpecifyPathDecl& path);

void ReportParallelPathWidths(const RtlirModule& instance,
                              const ScopeMap& constants,
                              const ExprTypeScope& types, DiagEngine& diag);

}  // namespace delta
