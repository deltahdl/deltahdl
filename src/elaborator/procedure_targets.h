#pragma once

#include <functional>
#include <string>
#include <vector>

#include "elaborator/called_names.h"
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

const std::vector<Expr*>* PartsOfTarget(const Expr& target);

void ForEachTargetIn(const Stmt* body, const TargetWalk& walk);

using CalledFinder = std::function<const ModuleItem*(const CalledName& called)>;
using CalledSink = std::function<void(const ModuleItem& called)>;

void ForEachCalledFrom(std::vector<CalledName> names, const CalledFinder& find,
                       const CalledSink& take);

void ForEachTargetOfSubroutine(const ModuleItem& subroutine,
                               const TargetWalk& walk);

}  // namespace delta
