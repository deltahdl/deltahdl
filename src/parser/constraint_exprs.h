#pragma once

#include <functional>
#include <vector>

namespace delta {

struct ClassMember;
struct ConstraintDistRef;
struct Expr;

void ForEachDistExpr(const std::vector<ConstraintDistRef>& refs,
                     const std::function<void(const Expr*)>& fn);

void ForEachConstraintExpr(const ClassMember& block,
                           const std::function<void(const Expr*)>& fn);

}  // namespace delta
