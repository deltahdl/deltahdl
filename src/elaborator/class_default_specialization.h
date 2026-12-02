#pragma once

#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/source_loc.h"
#include "parser/ast_type.h"

namespace delta {

class DiagEngine;
struct ClassDecl;
struct CompilationUnit;
struct Expr;

struct WrittenSpecialization {
  const ClassDecl* cls = nullptr;
  std::vector<DataType> args;
};

DataType SpecializationType(const Expr& name);

std::unordered_map<std::string_view, DataType> ClassTypeActuals(
    const ClassDecl& cls, const std::vector<DataType>& args);

void ReportClassWithoutDefaultSpecialization(const DataType& named,
                                             SourceLoc loc,
                                             const CompilationUnit& unit,
                                             DiagEngine& diag);

std::vector<WrittenSpecialization> ReportClassSpecializationsWithoutValues(
    const CompilationUnit& unit, DiagEngine& diag);

}  // namespace delta
