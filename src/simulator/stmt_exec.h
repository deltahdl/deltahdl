#pragma once

#include "common/types.h"
#include "simulator/exec_task.h"

namespace delta {

struct Stmt;
struct Expr;
class SimContext;
struct Variable;
class Arena;

ExecTask ExecStmt(const Stmt* stmt, SimContext& ctx, Arena& arena);

bool TryExecSystemCallTask(const Expr* expr, SimContext& ctx, Arena& arena);

bool IsForkBlockItemDecl(const Stmt* s);

void SpawnForkJoinNone(const Stmt* stmt, SimContext& ctx, Arena& arena);

const Stmt* ExecImmediateAssertInFunction(const Stmt* stmt, SimContext& ctx,
                                          Arena& arena);

void ExecEventTriggerInFunction(const Stmt* stmt, SimContext& ctx,
                                Arena& arena);

void TriggerEvent(Variable* var, SimContext& ctx);

void TriggerEventIn(Variable* var, SimContext& ctx, Region region);

}  // namespace delta
