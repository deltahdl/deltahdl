#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>

#include "common/types.h"
#include "simulator/eval_class_sync.h"
#include "simulator/instance_prefix_override.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"

namespace delta {

struct ArrayInfo;
struct ClassArrayRef;
struct ClassObject;
struct ClassTypeInfo;
struct DataType;
struct Expr;
struct FunctionArg;
struct ModuleItem;
struct Variable;
class Arena;

inline bool& CalleeOwnsThisFlag() {
  static thread_local bool flag = false;
  return flag;
}

inline bool& CalleeOwnsClassFlag() {
  static thread_local bool flag = false;
  return flag;
}

class CalleeOwnership {
 public:
  CalleeOwnership(bool owns_this, bool owns_class)
      : owned_this_(CalleeOwnsThisFlag()), owned_class_(CalleeOwnsClassFlag()) {
    CalleeOwnsThisFlag() = owns_this;
    CalleeOwnsClassFlag() = owns_class;
  }
  ~CalleeOwnership() {
    CalleeOwnsThisFlag() = owned_this_;
    CalleeOwnsClassFlag() = owned_class_;
  }
  CalleeOwnership(const CalleeOwnership&) = delete;
  CalleeOwnership& operator=(const CalleeOwnership&) = delete;

 private:
  bool owned_this_;
  bool owned_class_;
};

bool CalleeOwnsThis(const ModuleItem& func, SimContext& ctx);

class CalleeScopeAside {
 public:
  explicit CalleeScopeAside(SimContext& ctx) : ctx_(ctx) {
    if (ctx_.HasLocalScope()) {
      callee_ = ctx_.DetachScope();
      set_aside_ = true;
    }
    if (CalleeOwnsClassFlag()) {
      method_class_ = ctx_.CurrentMethodClass();
      ctx_.PopMethodClass();
      class_set_aside_ = true;
    }
    if (!CalleeOwnsThisFlag()) return;
    self_ = ctx_.CurrentThis();
    method_class_ = ctx_.CurrentMethodClass();
    ctx_.PopThis();
    ctx_.PopMethodClass();
    this_set_aside_ = true;
  }
  ~CalleeScopeAside() {
    if (class_set_aside_) ctx_.PushMethodClass(method_class_);
    if (this_set_aside_) {
      ctx_.PushMethodClass(method_class_);
      ctx_.PushThis(self_);
    }
    if (set_aside_) ctx_.RestoreScope(std::move(callee_));
  }
  CalleeScopeAside(const CalleeScopeAside&) = delete;
  CalleeScopeAside& operator=(const CalleeScopeAside&) = delete;

 private:
  SimContext& ctx_;
  Scope callee_;
  bool set_aside_ = false;
  ClassObject* self_ = nullptr;
  const ClassTypeInfo* method_class_ = nullptr;
  bool this_set_aside_ = false;
  bool class_set_aside_ = false;
};

class DeclarationThis {
 public:
  explicit DeclarationThis(SimContext& ctx)
      : ctx_(ctx), without_object_(CalleeOwnsClassFlag()) {
    if (without_object_) ctx_.PushThis(nullptr);
  }
  ~DeclarationThis() {
    if (without_object_) ctx_.PopThis();
  }
  DeclarationThis(const DeclarationThis&) = delete;
  DeclarationThis& operator=(const DeclarationThis&) = delete;

 private:
  SimContext& ctx_;
  bool without_object_;
};

class DeclarationScopeBelow {
 public:
  DeclarationScopeBelow(const ModuleItem* func, SimContext& ctx);
  ~DeclarationScopeBelow();
  DeclarationScopeBelow(const DeclarationScopeBelow&) = delete;
  DeclarationScopeBelow& operator=(const DeclarationScopeBelow&) = delete;

 private:
  SimContext& ctx_;
  DeclarationThis object_;
  CalleeOwnership kept_{false, false};
  std::optional<InstancePrefixOverride> in_callee_;
};

Expr* ActualOf(const ModuleItem* func, const Expr* call, size_t formal);

uint32_t ElementIndexAt(const ArrayInfo& info, uint32_t k);

uint32_t ArrayElementCount(const ArrayInfo& info);
std::string ArrayElementSuffixAt(const ArrayInfo& info, uint32_t k);

ArrayInfo ClassArrayShape(const ClassArrayRef& ref);

bool TryBindArrayArg(Expr* call_arg, const FunctionArg& formal,
                     const ModuleItem* func, SimContext& ctx, Arena& arena);

bool TryWritebackStagedArray(const FunctionArg& formal, Expr* actual,
                             const ModuleItem* func, SimContext& ctx,
                             Arena& arena);

bool RefPropertyTarget(const Expr* actual, SimContext& ctx, Arena& arena,
                       ClassObject*& obj, std::string& key);

Logic4Vec OutputFormalDefault(const DataType& type, uint32_t width,
                              const SimContext& ctx, Arena& arena);

void KeepStaticArrayFormal(const ModuleItem* func, const FunctionArg& formal,
                           SimContext& ctx, Arena& arena);

SyncHandle SyncActualOf(const FunctionArg& param, const Expr* actual,
                        const ModuleItem* func, SimContext& ctx, Arena& arena);

void BindRefSyncFormal(const FunctionArg& param, const Expr* actual,
                       const ModuleItem* func, SimContext& ctx, Arena& arena);

struct EventArgument {
  const ModuleItem* func;
  const FunctionArg& formal;
  const Expr* actual;
};

bool TryBindEventFormal(const EventArgument& arg, SimContext& ctx);

bool TryReturnEventFormal(const EventArgument& arg, Variable* held,
                          SimContext& ctx);

FunctionArg FoldedFormal(const FunctionArg& formal, SimContext& ctx,
                         Arena& arena);

const FunctionArg* FormalSeenFromCallee(const FunctionArg& formal,
                                        SimContext& ctx, Arena& arena);

uint32_t FormalWidthSeenFromCallee(const DataType& type, SimContext& ctx,
                                   Arena& arena);

}  // namespace delta
