#pragma once

#include "simulator/component_names.h"

namespace delta {

class Arena;
class SimContext;
struct Expr;
struct Stmt;

const Expr* WithComponentsNamed(const Expr* expr, SimContext& ctx,
                                Arena& arena);

const Expr* WithArgumentsNamed(const Expr* call, Naming naming, SimContext& ctx,
                               Arena& arena);

const Stmt* WithComponentsNamed(const Stmt* stmt, SimContext& ctx,
                                Arena& arena);

}  // namespace delta
