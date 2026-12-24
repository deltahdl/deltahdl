#pragma once

#include <cstddef>
#include <cstdint>
#include <string_view>
#include <vector>

#include "elaborator/typename_writer.h"
#include "elaborator/value_kind.h"

namespace delta {

class SimContext;
struct DataType;
struct Expr;
struct StructTypeInfo;

struct OperandType {
  ValueKind kind = ValueKind::kUnknown;
  SelfType type = {};
};

struct ArrayOperand {
  size_t dims = 0;
  OperandType element = {};
  std::vector<uint32_t> sizes = {};
  const StructTypeInfo* layout = nullptr;
  bool is_assoc = false;
};

ArrayOperand ArrayOperandOf(const Expr* operand, SimContext& ctx);

size_t LeavesOfElement(const ArrayOperand& array);

bool StartsAtCall(const Expr* operand);

bool PopsAnElement(std::string_view method);

bool GivesElementsOfReceiver(std::string_view method);

OperandType DeclaredOperandType(const Expr* operand, SimContext& ctx);

const DataType* DeclaredCallResult(const Expr* call, SimContext& ctx);

const Expr* TypedOperand(const Expr* expr, SimContext& ctx);

ValueKind SimSelfKind(const Expr* expr, SimContext& ctx);

}  // namespace delta
