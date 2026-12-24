#pragma once

#include "elaborator/typename_writer.h"
#include "elaborator/value_kind.h"

namespace delta {

class SimContext;
struct DataType;
struct Expr;

struct OperandType {
  ValueKind kind = ValueKind::kUnknown;
  SelfType type = {};
};

OperandType DeclaredOperandType(const Expr* operand, SimContext& ctx);

const DataType* DeclaredCallResult(const Expr* call, SimContext& ctx);

const Expr* TypedOperand(const Expr* expr, SimContext& ctx);

ValueKind SimSelfKind(const Expr* expr, SimContext& ctx);

}  // namespace delta
