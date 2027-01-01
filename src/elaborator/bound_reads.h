#pragma once

#include <string_view>
#include <vector>

#include "elaborator/value_scopes.h"

namespace delta {

struct Expr;
struct ModuleItem;

struct BoundReads {
  std::vector<const Expr*> not_constant = {};
  std::vector<const Expr*> checker_formals = {};
};

void CollectBoundReads(const Expr* bound, const NameScope& scope,
                       const ValueScopes& scopes, BoundReads& reads);

bool IsScopedName(const Expr& e);

const std::vector<ModuleItem*>* ItemsAround(const NameScope& scope);

}  // namespace delta
