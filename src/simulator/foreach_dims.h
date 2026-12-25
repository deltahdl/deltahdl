#pragma once

#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "simulator/eval_class_array.h"

namespace delta {

class Arena;
struct AssocArrayObject;
struct Expr;
struct QueueObject;
class SimContext;
struct Stmt;
struct StructFieldInfo;
struct Variable;

std::string GetForeachArrayName(const Expr* expr);

struct ForeachDim {
  std::string_view var;
  int64_t left = 0;
  bool descending = false;
  uint64_t size = 0;

  int64_t IndexAt(uint64_t pos) const {
    auto step = static_cast<int64_t>(pos);
    return descending ? left - step : left + step;
  }
};

std::vector<ForeachDim> DeclaredForeachDims(const Stmt* stmt, SimContext& ctx);

std::vector<ForeachDim> PropertyForeachDims(const Stmt* stmt, SimContext& ctx);

uint32_t ForeachArraySize(std::string_view name, SimContext& ctx);

struct ForeachElementDim {
  std::vector<Variable*> vars;
  const QueueObject* queue = nullptr;
  const AssocArrayObject* assoc = nullptr;
  AssocArrayObject* nested = nullptr;
  const Variable* shape = nullptr;
  bool skips_first = false;
};

ForeachElementDim ForeachElementDimOf(const Stmt* stmt, AssocArrayObject* aa,
                                      SimContext& ctx, Arena& arena);

struct ForeachElement {
  const QueueObject* queue = nullptr;
  const AssocArrayObject* assoc = nullptr;
};

ForeachElement ForeachElementAt(const ForeachElementDim& dim,
                                const std::vector<Logic4Vec>& keys, uint32_t i,
                                Arena& arena);

Logic4Vec ForeachElementIndex(const QueueObject& element, uint32_t p,
                              Arena& arena);

struct ForeachElementLevels {
  std::string prefix;
  std::vector<std::string_view> vars;
  std::optional<ClassArrayRef> class_ref = std::nullopt;
};

ForeachElementLevels ForeachElementLevelsOf(const Stmt* stmt, SimContext& ctx);

std::vector<Variable*> CreateForeachElementVars(
    const ForeachElementLevels& levels, SimContext& ctx);

const QueueObject* ForeachFixedElementQueue(const ForeachElementLevels& levels,
                                            const std::vector<Variable*>& fixed,
                                            SimContext& ctx);

struct ForeachLevelVars {
  std::span<Variable* const> vars;
  const Variable* shape = nullptr;
};

struct ForeachPackedTail {
  std::vector<ForeachDim> dims;
  std::vector<Variable*> vars;
};

ForeachPackedTail ForeachPackedTailOf(const ForeachLevelVars& levels);

std::vector<ForeachDim> ClassArrayForeachDims(const Stmt* stmt,
                                              const ClassArrayRef& ref,
                                              SimContext& ctx);

std::vector<ForeachDim> StructMemberForeachDims(const Stmt* stmt,
                                                const StructFieldInfo& member);

uint64_t ForeachCombinationCount(const std::vector<ForeachDim>& dims);

std::vector<Variable*> CreateForeachDimVars(const std::vector<ForeachDim>& dims,
                                            SimContext& ctx);

void SetForeachDimVars(const std::vector<ForeachDim>& dims,
                       const std::vector<Variable*>& vars, uint64_t n,
                       Arena& arena);

}  // namespace delta
