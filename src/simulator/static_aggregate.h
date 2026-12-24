#pragma once

#include <string_view>

namespace delta {

class Arena;
class SimContext;
struct Stmt;
struct Variable;

void RetainStaticAggregate(std::string_view frame, std::string_view name,
                           SimContext& ctx, Arena& arena);
bool RestoreStaticAggregate(std::string_view frame, std::string_view name,
                            SimContext& ctx);

void RetainStaticLocal(std::string_view frame, std::string_view name,
                       Variable* var, SimContext& ctx, Arena& arena);
void RestoreStaticLocal(std::string_view frame, std::string_view name,
                        Variable* kept, SimContext& ctx);

bool IsEffectivelyStaticLocal(const Stmt* stmt, std::string_view func_name,
                              SimContext& ctx);

std::string_view StaticDeclFrame(const Stmt* stmt, std::string_view func_name,
                                 SimContext& ctx);

bool IsAutomaticLocal(const Stmt& stmt, SimContext& ctx);

void RetainBlockAggregates(const Stmt& block, std::string_view frame,
                           SimContext& ctx, Arena& arena);
void RestoreBlockAggregates(const Stmt& block, std::string_view frame,
                            SimContext& ctx);

bool BlockOpensScope(const Stmt& block);

}  // namespace delta
