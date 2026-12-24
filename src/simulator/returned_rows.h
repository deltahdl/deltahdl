#pragma once

#include <optional>

namespace delta {

class Arena;
class SimContext;
struct Expr;
struct QueueObject;
struct ReturnedAggregate;

std::optional<ReturnedAggregate> CaptureAggregate(const Expr* returned,
                                                  SimContext& ctx,
                                                  Arena& arena);

ReturnedAggregate RowOfReturned(const ReturnedAggregate& whole,
                                const Expr* index, SimContext& ctx,
                                Arena& arena);

void FillFromReturned(QueueObject* q, const ReturnedAggregate& returned,
                      Arena& arena);

}  // namespace delta
