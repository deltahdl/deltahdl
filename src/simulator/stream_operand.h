#pragma once

namespace delta {

struct Expr;
class SimContext;

const Expr* OperandByItsStoredName(const Expr* operand, SimContext& ctx);

}  // namespace delta
