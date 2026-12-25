#pragma once

#include <string_view>

namespace delta {

struct Expr;
struct Logic4Vec;
struct Variable;
class SimContext;
class Arena;

Variable* ClassEventVariable(const Expr* expr, SimContext& ctx, Arena& arena);

std::string_view NameOfEvent(const Expr* written, SimContext& ctx);

Variable* EventArrayElement(const Expr* expr, SimContext& ctx, Arena& arena);

Variable* ContainedEventVariable(const Expr* expr, SimContext& ctx,
                                 Arena& arena);

Logic4Vec EventIdentityOf(const Expr* expr, SimContext& ctx, Arena& arena);

Variable* TriggerTargetEvent(const Expr* expr, std::string_view name,
                             SimContext& ctx);

bool EventTriggeredNow(const Variable& event, const SimContext& ctx);

bool TryClassEventTriggered(const Expr* expr, SimContext& ctx, Arena& arena,
                            Logic4Vec& out);

}  // namespace delta
