#pragma once

#include <vector>

namespace delta {

struct Expr;
struct ModuleItem;

Expr* DeclaredDefaultDisableIff(const std::vector<ModuleItem*>& items);

}  // namespace delta
