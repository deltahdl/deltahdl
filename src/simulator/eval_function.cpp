#include <cstdint>
#include <optional>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/array_value_receiver.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/covergroup_instance.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_assoc_class_handles.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_array_handles.h"
#include "simulator/eval_class_params.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_mailbox.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_semaphore.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

static ModuleItem* ResolveNonVirtualFromDeclared(std::string_view method_name,
                                                 const ClassTypeInfo* declared,
                                                 InstanceMethodInfo& info) {
  if (declared == nullptr || declared->is_interface) return nullptr;
  if (declared->FindVTableIndex(method_name) >= 0) return nullptr;
  const ClassTypeInfo* defining = nullptr;
  ModuleItem* method =
      info.obj->ResolveMethodForType(method_name, declared, &defining);
  if (method == nullptr) return nullptr;
  info.owner = defining;
  return method;
}

bool ResolveMethodByDeclaredClass(ClassObject* obj,
                                  std::string_view declared_class,
                                  std::string_view method_name, SimContext& ctx,
                                  InstanceMethodInfo& info) {
  info.obj = obj;
  if (obj == nullptr)
    return ResolveStaticThroughNull(method_name, declared_class, ctx, info);
  auto* declared_type = ctx.FindClassType(declared_class);
  info.method = ResolveNonVirtualFromDeclared(method_name, declared_type, info);
  if (!info.method)
    info.method = info.obj->ResolveVirtualMethod(method_name, &info.owner);
  if (!info.method) {
    const ClassTypeInfo* from = (declared_type && !declared_type->is_interface)
                                    ? declared_type
                                    : info.obj->type;
    info.method =
        info.obj->ResolveMethodForType(method_name, from, &info.owner);
  }
  return info.method != nullptr;
}

static bool ResolveMethodOnPropertyHandle(const MethodCallParts& parts,
                                          SimContext& ctx,
                                          InstanceMethodInfo& info) {
  ClassObject* self = ctx.CurrentThis();
  if (self == nullptr || NameDenotesVariable(parts.var_name, ctx)) return false;
  const ClassTypeInfo* enclosing = self->LevelRunning(ctx.CurrentMethodClass());
  std::string_view declared =
      PropertyClassName(self, enclosing, parts.var_name, ctx);
  if (declared.empty() || PropertyIsArray(enclosing, parts.var_name, ctx))
    return false;
  uint64_t handle =
      self->GetPropertyForType(parts.var_name, enclosing, ctx.GetArena())
          .ToUint64();
  if (handle == kNullClassHandle) {
    return ResolveThroughNullHandle(parts, declared, ctx, info);
  }
  return ResolveMethodByDeclaredClass(ctx.GetClassObject(handle), declared,
                                      parts.method_name, ctx, info);
}

bool NamesVariableSizeArray(std::string_view name, SimContext& ctx) {
  return ctx.FindQueue(name) != nullptr || ctx.FindAssocArray(name) != nullptr;
}

bool ResolveInstanceMethod(const MethodCallParts& parts, SimContext& ctx,
                           InstanceMethodInfo& info) {
  if (parts.var_name == "this")
    return ResolveMethodOnRunningObject(parts.method_name, ctx, info);
  auto class_type = ctx.GetVariableClassType(parts.var_name);
  if (!class_type.empty() && NamesVariableSizeArray(parts.var_name, ctx))
    return false;
  if (class_type.empty() || !NameDenotesVariable(parts.var_name, ctx))
    return ResolveMethodOnPropertyHandle(parts, ctx, info);
  auto handle = ctx.FindVariable(parts.var_name)->value.ToUint64();
  if (handle == kNullClassHandle) {
    return ResolveThroughNullHandle(parts, class_type, ctx, info);
  }
  return ResolveMethodByDeclaredClass(ctx.GetClassObject(handle), class_type,
                                      parts.method_name, ctx, info);
}

static Logic4Vec CallResult(bool is_void, const Variable* ret_var,
                            Arena& arena) {
  if (is_void) return MakeLogic4VecVal(arena, 1, 0);
  Logic4Vec result = ret_var->value;
  result.is_string = ret_var->is_string;
  return result;
}

static Logic4Vec ExecClassMethod(ClassMethodTarget target, const Expr* expr,
                                 SimContext& ctx, Arena& arena) {
  ModuleItem* method = target.method;
  bool is_void = (method->return_type.kind == DataTypeKind::kVoid);
  ctx.PushQueueRefFrame();
  ctx.PushAssocRefFrame();
  ctx.EnterSubroutinePackage(method);
  BindFunctionArgs(method, expr, ctx, arena);
  Variable dummy_ret;
  Variable* ret_var = &dummy_ret;
  if (!is_void) ret_var = CreateMethodReturnVariable(target, ctx);
  if (method->is_static_method) ctx.PushThis(nullptr);
  ExecFunctionBody(method, expr, ret_var, ctx, arena);
  if (method->is_static_method) ctx.PopThis();
  WritebackOutputArgs(method, expr, ctx, arena);
  WritebackQueueRefs(ctx);
  WritebackAssocRefs(ctx);
  return CallResult(is_void, ret_var, arena);
}

Logic4Vec RunInstanceMethod(const InstanceMethodInfo& info, const Expr* expr,
                            SimContext& ctx, Arena& arena) {
  const ClassTypeInfo* level =
      info.obj != nullptr ? info.obj->LevelRunning(info.owner) : info.owner;
  ctx.PushMethodClass(level);
  ctx.PushScope();
  Logic4Vec out;
  if (info.method->is_static_method) {
    BindClassParams(*level, ctx);
    out = ExecClassMethod({info.method, level}, expr, ctx, arena);
  } else {
    ctx.PushThis(info.obj);
    out = ExecClassMethod({info.method, level}, expr, ctx, arena);
    ctx.PopThis();
  }
  ctx.PopScope();
  ctx.PopMethodClass();
  return out;
}

static bool TryEvalSuperMethodCall(const Expr* expr, SimContext& ctx,
                                   Arena& arena, Logic4Vec& out) {
  MethodCallParts parts;
  if (!ExtractMethodCallParts(expr, parts)) return false;
  if (parts.var_name != "super") return false;
  InstanceMethodInfo info;
  if (!ResolveMethodThroughSuper(parts.method_name, ctx, info)) return false;
  out = RunInstanceMethod(info, expr, ctx, arena);
  return true;
}

static bool TryEvalClassMethodCall(const Expr* expr, SimContext& ctx,
                                   Arena& arena, Logic4Vec& out) {
  MethodCallParts parts;
  if (!ExtractHandleMethodCallParts(expr, arena, parts)) return false;
  InstanceMethodInfo info;
  if (!ResolveInstanceMethod(parts, ctx, info)) return false;
  out = RunInstanceMethod(info, expr, ctx, arena);
  return true;
}

std::string_view ScopedClassKey(const Expr* scope, Arena& arena) {
  if (scope->kind == ExprKind::kIdentifier) return scope->text;
  if (scope->kind != ExprKind::kMemberAccess || !scope->is_scope_resolution)
    return {};
  auto* key =
      arena.Create<std::string>(std::string(ScopedClassKey(scope->lhs, arena)) +
                                "::" + std::string(scope->rhs->text));
  return *key;
}

static bool TryEvalClassScopeCall(const Expr* expr, SimContext& ctx,
                                  Arena& arena, Logic4Vec& out) {
  const Expr* access = expr->lhs;
  if (access == nullptr || access->kind != ExprKind::kMemberAccess ||
      !access->is_scope_resolution)
    return false;
  const ClassTypeInfo* cls = ClassOfScope(access->lhs, ctx, arena);
  if (cls != nullptr && access->rhs->text == "new") {
    out = ConstructObjectOf(cls, expr, ctx, arena, expr->range.start);
    if (!access->lhs->elements.empty())
      ApplyClassParamOverrides({}, out.ToUint64(), ctx, arena);
    return true;
  }
  InstanceMethodInfo info;
  if (!FindMethodAlong(cls, access->rhs->text, info)) return false;
  if (!info.method->is_static_method) info.obj = ctx.CurrentThis();
  out = RunInstanceMethod(info, expr, ctx, arena);
  return true;
}

static Logic4Vec IdOfReferent(const Expr* call, SimContext& ctx, Arena& arena) {
  const int64_t kId = WeakReference::GetId(ReferentActual(call, ctx, arena));
  Logic4Vec id = MakeLogic4VecVal(arena, 64, static_cast<uint64_t>(kId));
  id.is_signed = true;
  return id;
}

static std::optional<uint64_t> MemberWeakReference(const Expr* call,
                                                   SimContext& ctx,
                                                   Arena& arena) {
  const Expr* receiver = call->lhs->lhs;
  const StructFieldInfo* field = StructMemberField(receiver, ctx);
  if (field == nullptr || !NamesBuiltInWeakReference(field->type_name, ctx))
    return std::nullopt;
  return EvalExpr(receiver, ctx, arena).ToUint64();
}

static std::optional<uint64_t> WeakReferenceCalled(const Expr* call,
                                                   SimContext& ctx,
                                                   Arena& arena) {
  MethodCallParts parts;
  if (!ExtractHandleMethodCallParts(call, arena, parts))
    return MemberWeakReference(call, ctx, arena);
  const Variable* var = ctx.FindVariable(parts.var_name);
  if (var == nullptr ||
      ctx.GetVariableClassType(parts.var_name) != "weak_reference")
    return std::nullopt;
  return var->value.ToUint64();
}

static bool TryEvalWeakRefMethodCall(const Expr* expr, SimContext& ctx,
                                     Arena& arena, Logic4Vec& out) {
  const Expr* access = expr->lhs;
  if (access == nullptr || access->kind != ExprKind::kMemberAccess)
    return false;
  const std::string_view kMethod = access->rhs->text;
  const bool kQueries = kMethod == "get";
  if (!kQueries && kMethod != "clear" && kMethod != "get_id") return false;
  const std::optional<uint64_t> kHandle = WeakReferenceCalled(expr, ctx, arena);
  if (!kHandle.has_value()) return false;
  if (kMethod == "get_id") {
    out = IdOfReferent(expr, ctx, arena);
    return true;
  }
  WeakReference* wr = ctx.FindWeakReferenceByHandle(*kHandle);
  out = MakeLogic4VecVal(arena, 64, kNullClassHandle);
  if (wr == nullptr) {
    ReportNullHandleCall(kMethod, expr->range.start, ctx);
  } else if (kQueries) {
    out = MakeLogic4VecVal(arena, 64, wr->Get());
  } else {
    wr->Clear();
  }
  return true;
}

static bool TryEvalWeakRefStaticCall(const Expr* expr, SimContext& ctx,
                                     Arena& arena, Logic4Vec& out) {
  const Expr* access = expr->lhs;
  if (access == nullptr || access->kind != ExprKind::kMemberAccess ||
      access->lhs->kind != ExprKind::kIdentifier ||
      access->lhs->text != "weak_reference")
    return false;
  if (access->rhs->text == "new") {
    out = EvalWeakReferenceNew(expr, ctx, arena);
    return true;
  }
  if (access->rhs->text != "get_id") return false;
  out = IdOfReferent(expr, ctx, arena);
  return true;
}

static bool TryBuiltinMethodCall(const Expr* expr, SimContext& ctx,
                                 Arena& arena, Logic4Vec& out) {
  const ArrayValueReceiver kReceiver(expr, ctx, arena);
  expr = kReceiver.Call();
  if (TryEvalSemaphoreMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalMailboxMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalCovergroupMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalProcessMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalEventTriggeredCall(expr, ctx, arena, out)) return true;
  if (TryEvalWeakRefMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalEnumMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalStringMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalArrayMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalClassArrayMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalQueueMethodCall(expr, ctx, arena, out)) return true;
  return TryEvalAssocMethodCall(expr, ctx, arena, out);
}

bool TryBuiltinMethodOfCallResult(const Expr* call, SimContext& ctx,
                                  Arena& arena, Logic4Vec& out) {
  return TryBuiltinMethodCall(call, ctx, arena, out) ||
         TryEvalReturnedValueMethod(call, ctx, arena, out);
}

static bool TryDispatchRandomizeMethod(const Expr* expr, SimContext& ctx,
                                       Arena& arena, Logic4Vec& out) {
  if (TryEvalRandomizeMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalScopeRandomizeCall(expr, ctx, arena, out)) return true;
  if (TryEvalObjectSrandom(expr, ctx, arena, out)) return true;
  if (TryEvalObjectGetRandState(expr, ctx, arena, out)) return true;
  return TryEvalObjectSetRandState(expr, ctx, arena, out);
}

static bool TryDispatchModeMethod(const Expr* expr, SimContext& ctx,
                                  Arena& arena, Logic4Vec& out) {
  if (TryEvalObjectConstraintMode(expr, ctx, arena, out)) return true;
  return TryEvalObjectRandMode(expr, ctx, arena, out);
}

static ModuleItem* FindCalledLet(const Expr* expr, SimContext& ctx,
                                 Arena& arena) {
  if (expr->callee.empty() && IsPackageScopedCall(expr))
    return ctx.FindLetDecl(ScopedClassKey(expr->lhs, arena));
  return FindVisibleLet(ctx, expr->callee);
}

static bool TryDispatchReceiverMethod(const Expr* expr, SimContext& ctx,
                                      Arena& arena, Logic4Vec& out) {
  if (TryDispatchModeMethod(expr, ctx, arena, out)) return true;
  CallResultReceiverScope receiver(expr, ctx, arena);
  if (TryBuiltinMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalSuperMethodCall(expr, ctx, arena, out)) return true;
  if (TryDispatchRandomizeMethod(expr, ctx, arena, out)) return true;
  if (TryEvalClassMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalCallResultMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalElementObjectMethodCall(expr, ctx, arena, out)) return true;
  if (TryEvalAssocElementMethodCall(expr, ctx, arena, out)) return true;
  return TryEvalMethodOnEvaluatedBase(expr, ctx, arena, out);
}

static bool TryDispatchMethodOrLet(const Expr* expr, SimContext& ctx,
                                   Arena& arena, Logic4Vec& out) {
  if (TryDispatchReceiverMethod(expr, ctx, arena, out)) return true;
  if (TryEvalWeakRefStaticCall(expr, ctx, arena, out)) return true;
  if (TryEvalProcessStaticCall(expr, ctx, arena, out)) return true;
  if (TryEvalClassScopeCall(expr, ctx, arena, out)) return true;
  if (TryEvalEnclosingStaticCall(expr, ctx, arena, out)) return true;
  if (TryEvalEnclosingInstanceCall(expr, ctx, arena, out)) return true;
  if (auto* let_decl = FindCalledLet(expr, ctx, arena)) {
    out = EvalLetExpansion(let_decl, expr, ctx, arena, CallContextWidth());
    return true;
  }
  return false;
}

static void EnterNonMethodBody(SimContext& ctx) {
  ctx.PushThis(nullptr);
  ctx.PushMethodClass(nullptr);
}

static void LeaveNonMethodBody(SimContext& ctx) {
  ctx.PopMethodClass();
  ctx.PopThis();
}

static void RunFunctionBody(const SubroutineTarget& target, const Expr* call,
                            Variable* ret_var, SimContext& ctx, Arena& arena) {
  const ModuleItem* func = target.func;
  ctx.PushFuncName(func->name);
  ctx.PushActiveNamedScope(func->name);
  SampleAtBlockEvent(func->name, true, ctx, arena);
  ctx.EnterFunction();
  ExecFunctionBodyInCallee(target, call, ret_var, ctx, arena);
  ctx.ExitFunction();
  SampleAtBlockEvent(func->name, false, ctx, arena);
  ctx.PopActiveNamedScope();
  ctx.PopFuncName();
}

Logic4Vec EvalFunctionCall(const Expr* expr, SimContext& ctx, Arena& arena) {
  Logic4Vec result;
  if (TryDispatchMethodOrLet(expr, ctx, arena, result)) return result;

  SubroutineTarget target = FindSubroutineTarget(expr, ctx, arena);
  const ModuleItem* func = target.func;
  if (!func) return MakeLogic4VecVal(arena, 1, 0);
  if (func->kind == ModuleItemKind::kDpiImport)
    return EvalDpiCall(target, expr, ctx, arena);

  bool is_static = func->is_static;
  bool is_void = (func->return_type.kind == DataTypeKind::kVoid);

  EnterCalleeInstance(ctx, target);
  if (is_static) {
    ctx.PushStaticScope(func->name);
  } else {
    ctx.PushScope();
  }
  ctx.EnterSubroutinePackage(func);
  BindGenBlockConsts(target, ctx, arena);

  ctx.PushQueueRefFrame();
  ctx.PushAssocRefFrame();
  BindActualsInCaller(func, expr, ctx, arena);

  Variable dummy_ret;
  Variable* ret_var = &dummy_ret;
  if (!is_void) {
    auto* existing = is_static ? ctx.FindLocalVariable(func->name) : nullptr;
    uint32_t ret_width = DeclaredTypeWidth(func->return_type, ctx);
    if (ret_width == 0) ret_width = 32;
    bool ret_signed = DeclaredTypeIsSigned(func->return_type, ctx);
    ret_var = existing
                  ? existing
                  : ctx.CreateLocalVariable(func->name, ret_width, ret_signed);
    ret_var->is_4state = DeclaredTypeIs4State(func->return_type, ctx);
    ret_var->is_real = DeclaredTypeIsReal(func->return_type, ctx);
  }

  EnterNonMethodBody(ctx);
  RunFunctionBody(target, expr, ret_var, ctx, arena);
  LeaveNonMethodBody(ctx);
  WritebackInCaller(func, expr, ctx, arena);
  result = CallResult(is_void, ret_var, arena);

  if (is_static) {
    ctx.PopStaticScope(func->name);
  } else {
    ctx.PopScope();
  }
  LeaveCalleeInstance(ctx);
  return result;
}

static void PushTaskCallScope(const SubroutineTarget& target, SimContext& ctx,
                              Arena& arena) {
  const ModuleItem* func = target.func;
  EnterCalleeInstance(ctx, target);
  bool is_static = func->is_static;
  if (is_static) {
    ctx.PushStaticScope(func->name);
  } else {
    ctx.PushScope();
  }
  BindGenBlockConsts(target, ctx, arena);
  ctx.PushQueueRefFrame();
  ctx.PushAssocRefFrame();
  ctx.PushFuncName(func->name);
}

static const ModuleItem* SetupTaskCallFromIdentifier(const Expr* expr,
                                                     SimContext& ctx,
                                                     Arena& arena) {
  SubroutineTarget target = FindSubroutineTarget(expr, ctx, arena);
  const ModuleItem* func = target.func;
  if (!func) return nullptr;
  bool is_task = func->kind == ModuleItemKind::kTaskDecl;
  bool is_void_func = func->kind == ModuleItemKind::kFunctionDecl &&
                      func->return_type.kind == DataTypeKind::kVoid;
  if (!is_task && !is_void_func) return nullptr;

  PushTaskCallScope(target, ctx, arena);
  if (is_void_func) ctx.EnterFunction();
  if (!func->func_args.empty()) BindActualsInCaller(func, expr, ctx, arena);
  EnterNonMethodBody(ctx);
  return func;
}

const ModuleItem* SetupTaskCall(const Expr* expr, SimContext& ctx,
                                Arena& arena) {
  if (expr->kind == ExprKind::kIdentifier ||
      expr->kind == ExprKind::kMemberAccess) {
    return SetupTaskCallFromIdentifier(expr, ctx, arena);
  }
  if (expr->kind != ExprKind::kCall) return nullptr;
  SubroutineTarget target = FindSubroutineTarget(expr, ctx, arena);
  const ModuleItem* func = target.func;
  if (!func || func->kind != ModuleItemKind::kTaskDecl) return nullptr;

  PushTaskCallScope(target, ctx, arena);
  BindActualsInCaller(func, expr, ctx, arena);
  EnterNonMethodBody(ctx);
  return func;
}

void TeardownTaskCall(const ModuleItem* func, const Expr* expr, SimContext& ctx,
                      Arena& arena) {
  LeaveNonMethodBody(ctx);
  WritebackInCaller(func, expr, ctx, arena);
  bool is_void_func = func->kind == ModuleItemKind::kFunctionDecl &&
                      func->return_type.kind == DataTypeKind::kVoid;
  if (is_void_func) ctx.ExitFunction();
  ctx.PopFuncName();
  bool is_static = func->is_static;
  if (is_static) {
    ctx.PopStaticScope(func->name);
  } else {
    ctx.PopScope();
  }
  LeaveCalleeInstance(ctx);
}

}  // namespace delta
