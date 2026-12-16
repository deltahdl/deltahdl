#pragma once

#include <functional>
#include <string_view>

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct ModuleDecl;
struct TypeShapeTables;

void ReportCallsOfDataNames(
    const ModuleDecl& decl, const CompilationUnit& unit,
    const std::function<bool(std::string_view)>& visible,
    const TypeShapeTables& tables, DiagEngine& diag);

void ReportClassMethodCalls(const CompilationUnit& unit, DiagEngine& diag);

}  // namespace delta
