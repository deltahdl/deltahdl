#pragma once

#include <cstdint>
#include <vector>

#include "common/types.h"

namespace delta {

struct Expr;
struct QueueObject;
struct ReturnedAggregate;
class SimContext;
class Arena;

bool FillRowsFromFixedArray(QueueObject* q, const Expr* src, SimContext& ctx,
                            Arena& arena);

bool FillRowsFromLeaves(QueueObject* q, const std::vector<uint32_t>& dims,
                        const std::vector<Logic4Vec>& leaves, Arena& arena);

void CollectElementQueueLeaves(const QueueObject& q, Arena& arena,
                               std::vector<Logic4Vec>& out);

bool StreamCastIntoQueue(QueueObject* q, const Expr* src, SimContext& ctx,
                         Arena& arena);

ReturnedAggregate AggregateOfElementQueue(const QueueObject& q, Arena& arena);

}  // namespace delta
