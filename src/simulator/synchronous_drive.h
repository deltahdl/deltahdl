#pragma once

namespace delta {

struct Stmt;
class Arena;
class SimContext;

bool TrySynchronousDrive(const Stmt* stmt, SimContext& ctx, Arena& arena);

}  // namespace delta
