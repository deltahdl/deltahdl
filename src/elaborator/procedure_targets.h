#pragma once

#include <functional>
#include <string>

#include "elaborator/sensitivity.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"

namespace delta {

using DriverPrefixer = std::function<std::string(const Expr*)>;
using TargetSink =
    std::function<void(const std::string& prefix, const Expr* target)>;

struct TargetWalk {
  const DriverPrefixer& prefix_of;
  const TargetSink& take;
};

void ForEachTargetIn(const Stmt* body, const TargetWalk& walk);

void ForEachTargetOfCalls(const Stmt* body, const FuncMap& funcs,
                          const TargetWalk& walk);

void ForEachTargetOfSubroutine(const ModuleItem& subroutine,
                               const TargetWalk& walk);

}  // namespace delta
