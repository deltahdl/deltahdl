#pragma once

#include <string_view>

#include "elaborator/packed_bound_rules.h"

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct Expr;

void ReportReadInUnpackedDim(const Expr& read, std::string_view rule,
                             DiagEngine& diag);

void ReportReadsInUnpackedDims(const CompilationUnit& unit,
                               OpenPackedBounds& open, DiagEngine& diag);

}  // namespace delta
