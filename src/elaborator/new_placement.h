#pragma once

#include "common/diagnostic.h"

namespace delta {

struct Expr;
struct ModuleDecl;
struct TypeShapeTables;

bool IsNewConstructor(const Expr* e);

void CheckNewPlacement(const ModuleDecl* decl, const TypeShapeTables& tables,
                       DiagEngine& diag);

}  // namespace delta
