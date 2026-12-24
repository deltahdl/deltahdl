#pragma once

#include <string_view>

#include "common/diagnostic.h"

namespace delta {

struct DataScope;
struct Expr;
struct ModuleDecl;
struct TypeShapeTables;

bool IsNewConstructor(const Expr* e);

bool HasArraySize(const Expr* constructor);

void ReportUnsizedNew(const Expr& target, const Expr* value,
                      const DataScope& scope, DiagEngine& diag);

void ReportUnsizedNewIn(std::string_view declared, const Expr* value,
                        const DataScope& scope, DiagEngine& diag);

void CheckNewPlacement(const ModuleDecl* decl, const TypeShapeTables& tables,
                       DiagEngine& diag);

}  // namespace delta
