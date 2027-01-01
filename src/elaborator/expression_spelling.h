#pragma once

#include <string>

namespace delta {

struct Expr;

bool SameExpression(const Expr* a, const Expr* b);

std::string Spelling(const Expr& name);

}  // namespace delta
