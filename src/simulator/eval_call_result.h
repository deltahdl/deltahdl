#pragma once

#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

#include "common/types.h"
#include "simulator/held_indexes.h"

namespace delta {

struct Expr;
struct ModuleItem;
struct Stmt;
class SimContext;
class Arena;

struct AssocArrayObject;
struct ClassTypeInfo;
struct QueueObject;
struct StructFieldInfo;
struct StructTypeInfo;
struct ReturnedAggregate {
  std::vector<Logic4Vec> elements;
  uint32_t elem_width = 32;
  uint32_t lo = 0;
  bool is_descending = false;
  bool is_4state = true;
  const StructTypeInfo* elem_layout = nullptr;
  std::vector<uint32_t> dim_los;
  std::vector<uint32_t> dim_sizes;
  std::vector<bool> dim_descending;
  const AssocArrayObject* assoc = nullptr;
  const QueueObject* rows = nullptr;
};

class FunctionBodyResultScope {
 public:
  explicit FunctionBodyResultScope(SimContext& ctx);
  ~FunctionBodyResultScope();
  FunctionBodyResultScope(const FunctionBodyResultScope&) = delete;
  FunctionBodyResultScope& operator=(const FunctionBodyResultScope&) = delete;

 private:
  SimContext& ctx_;
  std::unordered_map<const Expr*, Logic4Vec> set_aside_values_;
  const Expr* set_aside_base_;
  std::optional<ReturnedAggregate> set_aside_aggregate_;
  const StructTypeInfo* set_aside_layout_;
};

class CallResultReceiverScope {
 public:
  CallResultReceiverScope(const Expr* call, SimContext& ctx, Arena& arena);
  ~CallResultReceiverScope();
  CallResultReceiverScope(const CallResultReceiverScope&) = delete;
  CallResultReceiverScope& operator=(const CallResultReceiverScope&) = delete;

  bool Holds() const { return base_ != nullptr; }
  void Release();

 private:
  void HoldCall(const Expr* call, Arena& arena);
  void ReleaseCall();

  const Expr* base_ = nullptr;
  const Expr* outer_base_ = nullptr;
  std::optional<ReturnedAggregate> outer_aggregate_;
  const StructTypeInfo* outer_layout_ = nullptr;
  SimContext& ctx_;
  HeldIndexes indexes_;
};

bool StartsAtHeldCall(const Expr* side);

struct CalledFunction {
  const ModuleItem* func = nullptr;
  const ClassTypeInfo* owner = nullptr;
};

CalledFunction CalledFunctionOf(const Expr* call, SimContext& ctx,
                                Arena& arena);

const ModuleItem* CalledSubroutine(const Expr* call, SimContext& ctx,
                                   Arena& arena);

const ClassTypeInfo* CallResultClass(const Expr* call, SimContext& ctx);

bool ReceiverStartsAtCall(const Expr* access);

bool TryEvalReturnedValueMethod(const Expr* call, SimContext& ctx, Arena& arena,
                                Logic4Vec& out);

bool SelectsNamedMember(const Expr* expr);

void RecordReturnedAggregate(const Expr* returned, SimContext& ctx,
                             Arena& arena);

Logic4Vec EvalWithReturnedAggregate(const Expr* expr, SimContext& ctx,
                                    Arena& arena,
                                    std::optional<ReturnedAggregate>& returned);

std::optional<ReturnedAggregate> ArrayOfCallResult(const Expr* base,
                                                   SimContext& ctx,
                                                   Arena& arena);

std::optional<ReturnedAggregate> ArrayValueOfCall(const Expr* value,
                                                  SimContext& ctx,
                                                  Arena& arena);

void RecordReturnedTag(const Expr* returned);

void RecordReturnedLayout(const StructTypeInfo* layout);

void RecordPoppedElement(ReturnedAggregate popped);

void RecordReturnedVariableTag(const Expr* returned, SimContext& ctx);

Logic4Vec EvalWithReturnedTag(const Expr* expr, SimContext& ctx, Arena& arena,
                              std::string& tag, uint32_t context_width = 0);

Logic4Vec EvalRhsCarryingReturnedTag(const Stmt* stmt, SimContext& ctx,
                                     Arena& arena);

const Expr* TaggedElementTarget(const Stmt* stmt);

const StructTypeInfo* TagMemberLayout(const Expr* path_expr, SimContext& ctx,
                                      std::string& key);

bool TaggedUnionMemberKey(const Expr* lhs, SimContext& ctx, std::string& key);

bool ElementTagKey(const Expr* select, SimContext& ctx, Arena& arena,
                   std::string& key);

const StructTypeInfo* CallResultStructLayout(const Expr* call, SimContext& ctx,
                                             Arena& arena);

const StructFieldInfo* CallResultField(const Expr* access, SimContext& ctx,
                                       Arena& arena);

bool TryCallResultArrayAssign(const Stmt* stmt, SimContext& ctx, Arena& arena);

Logic4Vec MissingElementOf(const ReturnedAggregate& returned, Arena& arena);

Logic4Vec ElementOfReturnedAggregate(const ReturnedAggregate& returned,
                                     int64_t idx, Arena& arena);

Logic4Vec ElementOfReturnedSelect(const ReturnedAggregate& returned,
                                  const Expr* select, const Logic4Vec& index,
                                  SimContext& ctx, Arena& arena);

bool TryEvalCallResultMember(const Expr* expr, SimContext& ctx, Arena& arena,
                             Logic4Vec& out);

bool TryEvalCallResultMethodCall(const Expr* expr, SimContext& ctx,
                                 Arena& arena, Logic4Vec& out);

}  // namespace delta
