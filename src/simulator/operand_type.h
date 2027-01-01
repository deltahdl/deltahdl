#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

#include "elaborator/typename_writer.h"
#include "elaborator/value_kind.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/sim_context_types.h"
#include "simulator/variable.h"

namespace delta {

class SimContext;
struct DataType;
struct Expr;
struct StructFieldInfo;
struct StructTypeInfo;

struct DeclaredParts {
  const Variable* var = nullptr;
  const StructFieldInfo* field = nullptr;
  const DataType* type = nullptr;
  TypeScope scope = {};
};

struct OperandType {
  ValueKind kind = ValueKind::kUnknown;
  SelfType type = {};
  DeclaredParts parts = {};
};

struct ArrayOperand {
  size_t dims = 0;
  OperandType element = {};
  std::vector<uint32_t> sizes = {};
  const StructTypeInfo* layout = nullptr;
  bool is_assoc = false;
};

ArrayOperand ArrayOperandOf(const Expr* operand, SimContext& ctx);

std::vector<FixedDimShape> FixedBoundsOf(const Expr* operand, SimContext& ctx);

size_t LeavesOfElement(const ArrayOperand& array);

bool StartsAtCall(const Expr* operand);

bool PopsAnElement(std::string_view method);

bool GivesElementsOfReceiver(std::string_view method);

OperandType DeclaredOperandType(const Expr* operand, SimContext& ctx);

std::optional<PackedLevel> CallResultLevel(const Expr* call, uint32_t width,
                                           SimContext& ctx);

const StructTypeInfo* StructLayoutOfValue(const Expr* value, SimContext& ctx);

const DataType* DeclaredCallResult(const Expr* call, SimContext& ctx);

const Expr* TypedOperand(const Expr* expr, SimContext& ctx);

ValueKind SimSelfKind(const Expr* expr, SimContext& ctx);

}  // namespace delta
