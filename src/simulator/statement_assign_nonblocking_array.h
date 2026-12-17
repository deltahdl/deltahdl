#pragma once

#include <memory>

namespace delta {

struct Event;
struct HeldArray;
struct Stmt;
class SimContext;
class Arena;

std::shared_ptr<HeldArray> HoldArrayAssign(const Stmt* stmt, SimContext& ctx,
                                           Arena& arena);

Event* ArrayUpdateEvent(std::shared_ptr<HeldArray> held, SimContext& ctx);

}  // namespace delta
