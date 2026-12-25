#include "simulator/eval_instance_task.h"

#include <algorithm>
#include <iterator>
#include <string>
#include <string_view>
#include <unordered_map>

#include "common/arena.h"
#include "common/source_loc.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/array_value_receiver.h"
#include "simulator/class_object.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_assoc_class_handles.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_array_handles.h"
#include "simulator/eval_class_params.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"

namespace delta {

static bool ResolveTaskByScope(const Expr* expr, SimContext& ctx, Arena& arena,
                               InstanceMethodInfo& call) {
  const Expr* access = expr->kind == ExprKind::kCall ? expr->lhs : expr;
  if (access == nullptr || access->kind != ExprKind::kMemberAccess ||
      !access->is_scope_resolution ||
      !FindMethodAlong(ClassOfScope(access->lhs, ctx, arena), access->rhs->text,
                       call))
    return false;
  call.obj = call.method->is_static_method ? nullptr : ctx.CurrentThis();
  return true;
}

static bool IsPackageQualifiedName(const Expr* expr) {
  return expr->kind == ExprKind::kMemberAccess && expr->is_scope_resolution &&
         expr->lhs->kind == ExprKind::kIdentifier;
}

bool ExtractHandleAccessParts(const Expr* access, Arena& arena,
                              MethodCallParts& out) {
  if (access == nullptr || access->kind != ExprKind::kMemberAccess)
    return false;
  const Expr* handle = access->lhs;
  if (handle->kind == ExprKind::kIdentifier) {
    out.var_name = handle->text;
  } else if (!access->is_scope_resolution && IsPackageQualifiedName(handle)) {
    auto* key = arena.Create<std::string>(std::string(handle->lhs->text) + "." +
                                          std::string(handle->rhs->text));
    out.var_name = *key;
  } else {
    return false;
  }
  out.method_name = access->rhs->text;
  out.loc = access->rhs->range.start;
  return true;
}

bool ExtractHandleMethodCallParts(const Expr* expr, Arena& arena,
                                  MethodCallParts& out) {
  return ExtractHandleAccessParts(expr->lhs, arena, out);
}

static bool ResolveMethodByParts(const MethodCallParts& parts, SimContext& ctx,
                                 InstanceMethodInfo& call) {
  if (parts.var_name == "super") {
    return ResolveMethodThroughSuper(parts.method_name, ctx, call);
  }
  return ResolveInstanceMethod(parts, ctx, call);
}

static bool ResolveMethodOnStaticHandle(const Expr* access, SimContext& ctx,
                                        Arena& arena,
                                        InstanceMethodInfo& call) {
  StaticPropertyRef ref;
  if (!ResolveStaticPropertyBase(access->lhs, ctx, arena, ref)) return false;
  std::string_view declared_key;
  ClassObject* obj = StaticPropertyObject(ref, ctx, &declared_key);
  return ResolveMethodByDeclaredClass(obj, declared_key, access->rhs->text, ctx,
                                      call);
}

bool ResolveMethodThroughHandle(ClassObject* obj, const Expr* access,
                                SimContext& ctx, InstanceMethodInfo& call) {
  const ClassTypeInfo* declared = DeclaredClassOfHandle(access->lhs, ctx);
  return ResolveMethodByDeclaredClass(
      obj, declared != nullptr ? declared->name : std::string_view{},
      access->rhs->text, ctx, call);
}

static bool HeldHandleProperty(const Expr* base, SimContext& ctx,
                               Arena& arena) {
  if (base->kind != ExprKind::kMemberAccess) return false;
  if (base->is_scope_resolution) {
    StaticPropertyRef ref;
    return ResolveStaticPropertyBase(base, ctx, arena, ref);
  }
  const ClassObject* owner =
      ctx.GetClassObject(EvalExpr(base->lhs, ctx, arena).ToUint64());
  if (owner == nullptr) return false;
  return !PropertyClassName(owner, owner->type, base->rhs->text, ctx).empty() &&
         !PropertyIsArray(owner->type, base->rhs->text, ctx);
}

static bool ResolveMethodOnEvaluatedBase(const Expr* access, SimContext& ctx,
                                         Arena& arena, InstanceMethodInfo& call,
                                         bool report_null) {
  if (access == nullptr || access->is_scope_resolution) return false;
  if (ResolveMethodOnStaticHandle(access, ctx, arena, call)) return true;
  if (access->lhs->kind == ExprKind::kIdentifier) return false;
  if (SelectsElementQueue(access->lhs, ctx, arena)) return false;
  ClassObject* obj =
      ctx.GetClassObject(EvalExpr(access->lhs, ctx, arena).ToUint64());
  const bool kResolved = ResolveMethodThroughHandle(obj, access, ctx, call);
  if (kResolved || obj != nullptr) return kResolved;
  if (report_null && HeldHandleProperty(access->lhs, ctx, arena))
    ReportNullHandleCall(access->rhs->text, access->rhs->range.start, ctx);
  return false;
}

static bool StartsAtACall(const Expr* base) {
  const Expr* e = base;
  while (e->kind == ExprKind::kMemberAccess) e = e->lhs;
  return e->kind == ExprKind::kCall;
}

bool TryEvalMethodOnEvaluatedBase(const Expr* expr, SimContext& ctx,
                                  Arena& arena, Logic4Vec& out) {
  if (expr->lhs == nullptr || expr->lhs->kind != ExprKind::kMemberAccess ||
      StartsAtACall(expr->lhs->lhs)) {
    return false;
  }
  InstanceMethodInfo info;
  if (!ResolveMethodOnEvaluatedBase(expr->lhs, ctx, arena, info, true)) {
    return false;
  }
  out = RunInstanceMethod(info, expr, ctx, arena);
  return true;
}

static bool ResolveMethodNamedBare(const Expr* expr, SimContext& ctx,
                                   Arena& arena, InstanceMethodInfo& call) {
  MethodCallParts parts;
  if (expr->kind == ExprKind::kMemberAccess && !expr->is_scope_resolution) {
    if (ExtractHandleAccessParts(expr, arena, parts)) {
      return ResolveMethodByParts(parts, ctx, call) ||
             ResolveMethodOnStaticHandle(expr, ctx, arena, call);
    }
    return ResolveElementObjectMethod(expr, ctx, arena, call, false) ||
           ResolveAssocElementMethod(expr, ctx, arena, call, false) ||
           ResolveMethodOnEvaluatedBase(expr, ctx, arena, call, false);
  }
  if (expr->kind != ExprKind::kIdentifier) return false;
  return ResolveMethodOnRunningObject(expr->text, ctx, call);
}

static bool ResolveMethodOfStatement(const Expr* expr, SimContext& ctx,
                                     Arena& arena, InstanceMethodInfo& call) {
  if (expr->kind != ExprKind::kCall) {
    return ResolveMethodNamedBare(expr, ctx, arena, call);
  }
  if (expr->lhs != nullptr && expr->lhs->kind == ExprKind::kIdentifier &&
      !expr->callee.empty()) {
    return ResolveMethodOnRunningObject(expr->callee, ctx, call);
  }
  MethodCallParts parts;
  if (ExtractHandleMethodCallParts(expr, arena, parts)) {
    parts.loc = SourceLoc{};
    return ResolveMethodByParts(parts, ctx, call) ||
           ResolveMethodOnStaticHandle(expr->lhs, ctx, arena, call);
  }
  return ResolveElementObjectMethod(expr->lhs, ctx, arena, call, false) ||
         ResolveAssocElementMethod(expr->lhs, ctx, arena, call, false) ||
         ResolveMethodOnEvaluatedBase(expr->lhs, ctx, arena, call, false);
}

bool SetupInstanceTaskCall(const Expr* expr, SimContext& ctx, Arena& arena,
                           InstanceMethodInfo& call) {
  if (!ResolveMethodOfStatement(expr, ctx, arena, call) &&
      !ResolveTaskByScope(expr, ctx, arena, call))
    return false;
  if (call.method->kind != ModuleItemKind::kTaskDecl) return false;
  if (call.obj != nullptr) call.owner = call.obj->LevelRunning(call.owner);
  const bool kIsStatic = call.method->is_static_method;
  ctx.PushMethodClass(call.owner);
  ctx.PushScope();
  if (kIsStatic) {
    BindClassParams(*call.owner, ctx);
  } else {
    ctx.PushThis(call.obj);
  }
  ctx.PushQueueRefFrame();
  ctx.PushAssocRefFrame();
  BodyStaticFrame frame = StaticFrameOfBody(call.method, ctx, arena);
  ctx.PushFuncName(frame.name);
  ctx.EnterSubroutinePackage(call.method);
  BindFunctionArgs(call.method, expr, ctx, arena);
  if (kIsStatic) ctx.PushThis(nullptr);
  EnterStaticFrameOwner(ctx, frame.owner);
  return true;
}

void TeardownInstanceTaskCall(const InstanceMethodInfo& call, const Expr* expr,
                              SimContext& ctx, Arena& arena) {
  const bool kIsStatic = call.method->is_static_method;
  if (kIsStatic) ctx.PopThis();
  LeaveStaticFrameOwner(ctx);
  WritebackOutputArgs(call.method, expr, ctx, arena);
  WritebackQueueRefs(ctx);
  WritebackAssocRefs(ctx);
  if (!kIsStatic) ctx.PopThis();
  ctx.PopFuncName();
  ctx.PopScope();
  ctx.PopMethodClass();
}

static bool CallableWithoutParens(const ModuleItem* method) {
  if (method == nullptr || method->kind != ModuleItemKind::kFunctionDecl ||
      method->name == "new") {
    return false;
  }
  for (const auto& arg : method->func_args) {
    if (arg.default_value == nullptr) return false;
  }
  return true;
}

static const ModuleItem* MethodOfClassChain(const ClassTypeInfo* cls,
                                            std::string_view name) {
  InstanceMethodInfo found;
  FindMethodAlong(cls, name, found);
  return found.method;
}

static const ModuleItem* MethodNamedAsAValue(const Expr* expr, SimContext& ctx,
                                             Arena& arena) {
  if (expr->kind == ExprKind::kIdentifier) {
    const ClassTypeInfo* scope = ctx.CurrentMethodClass();
    if (scope == nullptr && ctx.CurrentThis() != nullptr) {
      scope = ctx.CurrentThis()->type;
    }
    return MethodOfClassChain(scope, expr->text);
  }
  if (expr->is_scope_resolution)
    return MethodOfClassChain(ClassOfScope(expr->lhs, ctx, arena),
                              expr->rhs->text);
  MethodCallParts parts;
  InstanceMethodInfo call;
  if (!ExtractHandleAccessParts(expr, arena, parts)) return nullptr;
  parts.loc = SourceLoc::None();
  if (!ResolveMethodByParts(parts, ctx, call) &&
      !ResolveMethodOnStaticHandle(expr, ctx, arena, call)) {
    return nullptr;
  }
  return call.method;
}

static const Expr* ParenFreeCall(const Expr* name, SimContext& ctx) {
  auto [it, fresh] = ctx.ParenFreeCalls().try_emplace(name, nullptr);
  if (fresh) {
    Arena& arena = ctx.GetArena();
    auto* call = arena.Create<Expr>();
    call->kind = ExprKind::kCall;
    call->callee = name->text;
    call->lhs = arena.Create<Expr>(*name);
    call->range = name->range;
    call->with_expr = name->with_expr;
    call->lhs->with_expr = nullptr;
    it->second = call;
  }
  return it->second;
}

static bool TryEvalParenFreeRandomize(const Expr* expr, SimContext& ctx,
                                      Arena& arena, Logic4Vec& out) {
  const bool kMember = expr->kind == ExprKind::kMemberAccess;
  MethodCallParts parts;
  if (kMember && !ExtractHandleAccessParts(expr, arena, parts)) return false;
  if ((kMember ? parts.method_name : expr->text) != "randomize") return false;
  const Expr* call = ParenFreeCall(expr, ctx);
  return TryEvalScopeRandomizeCall(call, ctx, arena, out) ||
         TryEvalRandomizeMethodCall(call, ctx, arena, out);
}

static bool NamesMethodCalledBare(std::string_view name) {
  constexpr std::string_view kNames[] = {
      "size",    "num",     "sum",     "product", "and",    "or",     "xor",
      "len",     "toupper", "tolower", "atoi",    "atohex", "atooct", "atobin",
      "atoreal", "first",   "last",    "next",    "prev",   "name"};
  return std::ranges::find(kNames, name) != std::ranges::end(kNames);
}

static bool TryEvalBareMethodOfCallResult(const Expr* expr, SimContext& ctx,
                                          Arena& arena, Logic4Vec& out) {
  if (!ReceiverStartsAtCall(expr) || !NamesMethodCalledBare(expr->rhs->text)) {
    return false;
  }
  const Expr* call = ParenFreeCall(expr, ctx);
  CallResultReceiverScope receiver(call, ctx, arena);
  if (!TryBuiltinMethodOfCallResult(call, ctx, arena, out)) {
    out = EvalMemberAccess(expr, ctx, arena);
  }
  return true;
}

static bool NamesArrayMethodCalledBare(std::string_view name) {
  constexpr std::string_view kNames[] = {
      "size", "num",     "delete", "sort", "rsort", "reverse",   "shuffle",
      "sum",  "product", "and",    "or",   "xor",   "pop_front", "pop_back"};
  return std::ranges::find(kNames, name) != std::ranges::end(kNames);
}

static bool TryEvalBareMethodOfArrayProperty(const Expr* expr, SimContext& ctx,
                                             Arena& arena, Logic4Vec& out) {
  if (expr->kind != ExprKind::kMemberAccess || expr->is_scope_resolution ||
      !NamesArrayMethodCalledBare(expr->rhs->text)) {
    return false;
  }
  if (expr->lhs->kind == ExprKind::kIdentifier &&
      BareNamePropertyClass(expr->lhs, ctx) == nullptr) {
    return false;
  }
  const Expr* written = ParenFreeCall(expr, ctx);
  CallResultReceiverScope receiver(written, ctx, arena);
  const ArrayValueReceiver kReceiver(written, ctx, arena);
  const Expr* call = kReceiver.Call();
  return TryEvalArrayMethodCall(call, ctx, arena, out) ||
         TryEvalClassArrayMethodCall(call, ctx, arena, out) ||
         TryEvalQueueMethodCall(call, ctx, arena, out) ||
         TryEvalAssocMethodCall(call, ctx, arena, out);
}

static bool IsTypedConstructorCall(const Expr* expr) {
  return expr->kind == ExprKind::kMemberAccess && expr->is_scope_resolution &&
         expr->rhs->text == "new";
}

bool TryEvalParenFreeMethodCall(const Expr* expr, SimContext& ctx, Arena& arena,
                                Logic4Vec& out) {
  if (TryEvalParenFreeRandomize(expr, ctx, arena, out)) return true;
  if (TryEvalBareMethodOfCallResult(expr, ctx, arena, out)) return true;
  if (!IsTypedConstructorCall(expr) &&
      !CallableWithoutParens(MethodNamedAsAValue(expr, ctx, arena))) {
    return TryEvalBareMethodOfArrayProperty(expr, ctx, arena, out);
  }
  out = EvalExpr(ParenFreeCall(expr, ctx), ctx, arena);
  return true;
}

static bool NamesASubroutine(const Expr* expr, SimContext& ctx, Arena& arena) {
  if (expr->kind != ExprKind::kIdentifier &&
      expr->kind != ExprKind::kMemberAccess) {
    return false;
  }
  return FindSubroutineTarget(expr, ctx, arena).func != nullptr;
}

void ExecCallStmtExpr(const Expr* expr, SimContext& ctx, Arena& arena) {
  if (IsSuperNew(*expr)) return;
  InstanceMethodInfo call;
  if (ResolveMethodNamedBare(expr, ctx, arena, call)) {
    RunInstanceMethod(call, expr, ctx, arena);
    return;
  }
  EvalExpr(NamesASubroutine(expr, ctx, arena) ? ParenFreeCall(expr, ctx) : expr,
           ctx, arena);
}

}  // namespace delta
