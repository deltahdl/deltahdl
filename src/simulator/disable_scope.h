#pragma once

#include <string>
#include <string_view>
#include <vector>

namespace delta {

struct Expr;
struct Process;
struct RtlirModule;
class SimContext;

struct DisabledScope {
  std::string key;
  std::vector<Process*> running;
};

DisabledScope FindDisabledScope(const Expr* name,
                                const std::vector<Process*>& procs,
                                SimContext& ctx);

std::string StandingPlace(const Process& proc);

bool RunningFunctionDeclares(const Expr* name, SimContext& ctx);

void DeclareModuleNamedScopes(const RtlirModule& mod,
                              std::string_view inst_prefix, SimContext& ctx);

}  // namespace delta
