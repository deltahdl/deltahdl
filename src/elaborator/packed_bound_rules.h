#pragma once

#include <functional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/type_eval.h"

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct Expr;
struct ModuleItem;
struct RtlirModule;

struct OpenPackedBound {
  SourceLoc loc = {};
  std::vector<std::string_view> xz_if = {};
  std::vector<std::string_view> real_if = {};
  std::vector<std::string_view> variable_unless_constant = {};
  const Expr* unpacked_read = nullptr;
  std::string_view unpacked_rule = {};
};

using OpenPackedBounds = std::unordered_map<const std::vector<ModuleItem*>*,
                                            std::vector<OpenPackedBound>>;

void ReportPackedBounds(const CompilationUnit& unit, const TypedefMap& typedefs,
                        OpenPackedBounds& open, DiagEngine& diag);

void JudgeOpenPackedBounds(
    const std::vector<OpenPackedBound>& open, const RtlirModule& mod,
    const std::function<bool(std::string_view)>& is_constant, DiagEngine& diag);

}  // namespace delta
