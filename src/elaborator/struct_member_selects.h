#pragma once

#include <cstddef>
#include <functional>
#include <string_view>

#include "elaborator/type_site_lookup.h"

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct DataType;
struct Expr;

struct SitedType {
  const DataType* type = nullptr;
  TypeSite site = {};
  std::size_t dims = 0;
};

SitedType ThroughTypedefsAt(const CompilationUnit& unit, SitedType named);

using RootTypeOf = std::function<SitedType(const Expr& root)>;

void ReportNoMember(const Expr& access, const DataType& aggregate,
                    std::string_view type_name, DiagEngine& diag);

void ReportMemberOfPackedArray(const Expr& access, DiagEngine& diag);

void ReportUndeclaredAggregateMember(const Expr& access,
                                     const CompilationUnit& unit,
                                     const RootTypeOf& root_type,
                                     DiagEngine& diag);

}  // namespace delta
