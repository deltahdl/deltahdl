#include "simulator/eval_class_array_handles.h"

#include <cstdint>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_assoc_class_handles.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_sync.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_semaphore.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"

namespace delta {

namespace {

std::string_view ElementClassKey(const ClassArrayRef& ref, SimContext& ctx) {
  if (ref.static_owner != nullptr) return {};
  return PropertyClassName(ref.obj, ref.level, ref.prop->name, ctx);
}

const Expr* SingleIndexSelect(const Expr* expr) {
  if (expr->kind != ExprKind::kSelect || expr->index_end != nullptr) {
    return nullptr;
  }
  return expr;
}

const Expr* SelectOfMemberAccess(const Expr* expr) {
  if (expr == nullptr || expr->kind != ExprKind::kMemberAccess ||
      expr->is_scope_resolution || expr->rhs == nullptr ||
      expr->rhs->kind != ExprKind::kIdentifier) {
    return nullptr;
  }
  return SingleIndexSelect(expr->lhs);
}

std::string_view DeclaredArrayElementClass(const Expr* base, SimContext& ctx) {
  std::string_view key;
  if (base->kind == ExprKind::kIdentifier) {
    key = base->text;
  } else if (base->kind == ExprKind::kMemberAccess &&
             base->is_scope_resolution) {
    key = ScopedOrBareTargetKey(base, ctx.GetArena());
  }
  if (key.empty() || ctx.FindArrayInfo(key) == nullptr) return {};
  std::string_view cls = ctx.GetVariableClassType(key);
  bool holds_handles = ctx.FindClassType(cls) != nullptr ||
                       BuiltinSyncKindOf(cls, ctx) != SyncKind::kNone;
  return holds_handles ? cls : std::string_view{};
}

const Expr* ElementGivenNew(const Stmt* stmt) {
  const Expr* rhs = stmt->rhs;
  return rhs->kind == ExprKind::kCall && rhs->text == "new"
             ? SingleIndexSelect(stmt->lhs)
             : nullptr;
}

Logic4Vec NewObjectForElement(const Expr* element, const Expr* rhs,
                              SimContext& ctx, Arena& arena) {
  const std::string_view kDeclared =
      SelectsOwnProperty(element, ctx)
          ? std::string_view{}
          : ctx.GetVariableClassType(CompoundRootName(element, arena));
  if (BuiltinSyncKindOf(kDeclared, ctx) != SyncKind::kNone)
    return NewContainedSyncObject(rhs, kDeclared, ctx, arena);
  return NewObjectOf(DeclaredClassOfHandle(element, ctx), rhs, ctx, arena,
                     rhs->range.start);
}

bool ReadElementObjectProperty(const Expr* access, SimContext& ctx,
                               Arena& arena, Logic4Vec& out) {
  const ClassObject* obj =
      ctx.GetClassObject(EvalExpr(access->lhs, ctx, arena).ToUint64());
  if (obj == nullptr) return false;
  out = ReadThroughHandle(*obj, access, ctx, arena);
  return true;
}

bool TryEvalDeclaredArrayElementMember(const Expr* expr, SimContext& ctx,
                                       Arena& arena, Logic4Vec& out) {
  const Expr* sel = SelectOfMemberAccess(expr);
  if (sel == nullptr || DeclaredArrayElementClass(sel->base, ctx).empty())
    return false;
  return ReadElementObjectProperty(expr, ctx, arena, out);
}

}  // namespace

ElementMember MemberOfHandleElement(const Expr* access, SimContext& ctx,
                                    Arena& arena) {
  ElementMember member;
  member.element = SingleIndexSelect(MemberChainRoot(access, member.path));
  if (member.element == nullptr) return member;
  member.declared = DeclaredClassOfHandle(member.element, ctx);
  if (member.declared == nullptr) return member;
  member.obj =
      ctx.GetClassObject(EvalExpr(member.element, ctx, arena).ToUint64());
  return member;
}

Logic4Vec ConstructElementObject(const Expr* rhs, std::string_view class_type,
                                 SimContext& ctx, Arena& arena) {
  if (BuiltinSyncKindOf(class_type, ctx) != SyncKind::kNone) {
    return NewContainedSyncObject(rhs, class_type, ctx, arena);
  }
  return EvalClassNew(class_type, rhs, ctx, arena, rhs->range.start);
}

bool TryClassArrayElementNewAssign(const Stmt* stmt, SimContext& ctx,
                                   Arena& arena) {
  const Expr* lhs = ElementGivenNew(stmt);
  if (lhs == nullptr) return false;
  ClassArrayRef ref;
  if (!ResolveClassArray(lhs->base, ctx, arena, ref) ||
      ref.prop->element_queue != nullptr)
    return false;
  std::string_view class_key = ElementClassKey(ref, ctx);
  if (class_key.empty()) return false;
  Logic4Vec idx_val = EvalExpr(lhs->index, ctx, arena);
  Logic4Vec handle = ConstructElementObject(stmt->rhs, class_key, ctx, arena);
  if (HasUnknownBits(idx_val)) return true;
  int64_t index = SelectBoundValue(idx_val);
  if (!ref.Holds(index)) return true;
  ref.obj->SetProperty(ClassArrayRefElementKey(ref, index), handle);
  ctx.NotifyClassHandleWatchers(ref.obj->handle);
  return true;
}

bool TryElementNewAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  const Expr* lhs = ElementGivenNew(stmt);
  if (lhs == nullptr) return false;
  PerformBlockingAssign(lhs, NewObjectForElement(lhs, stmt->rhs, ctx, arena),
                        ctx, arena);
  return true;
}

bool TryEvalClassArrayElementMember(const Expr* expr, SimContext& ctx,
                                    Arena& arena, Logic4Vec& out) {
  const Expr* sel = SelectOfMemberAccess(expr);
  if (sel == nullptr) return false;
  ClassArrayRef ref;
  if (!ResolveClassArray(sel->base, ctx, arena, ref) ||
      ElementClassKey(ref, ctx).empty()) {
    return false;
  }
  return ReadElementObjectProperty(expr, ctx, arena, out);
}

bool TryEvalElementObjectMember(const Expr* expr, SimContext& ctx, Arena& arena,
                                Logic4Vec& out) {
  return TryEvalQueueElementMember(expr, ctx, arena, out) ||
         TryEvalDeclaredArrayElementMember(expr, ctx, arena, out) ||
         TryEvalClassArrayElementMember(expr, ctx, arena, out) ||
         TryEvalAssocElementMember(expr, ctx, arena, out);
}

bool TryEvalPathPastElementObject(const Expr* expr, SimContext& ctx,
                                  Arena& arena, Logic4Vec& out) {
  if (SelectOfMemberAccess(expr) != nullptr) return false;
  const ElementMember kMember = MemberOfHandleElement(expr, ctx, arena);
  if (kMember.obj == nullptr) return false;
  out = ResolveClassFieldChain(kMember.obj, kMember.declared, kMember.path, ctx,
                               arena);
  return true;
}

static bool SelectsAHandleElement(const Expr* sel, SimContext& ctx,
                                  Arena& arena, std::string_view& declared) {
  declared = DeclaredArrayElementClass(sel->base, ctx);
  if (!declared.empty()) return true;
  const QueueObject* q = FindQueueOfBase(sel->base, ctx, arena);
  if (q == nullptr || !q->holds_class_handles) return false;
  const ClassTypeInfo* cls = DeclaredClassOfHandle(sel, ctx);
  if (cls != nullptr) declared = cls->name;
  return true;
}

bool ResolveElementObjectMethod(const Expr* access, SimContext& ctx,
                                Arena& arena, InstanceMethodInfo& info,
                                bool report_null) {
  const Expr* sel = SelectOfMemberAccess(access);
  std::string_view declared;
  if (sel == nullptr || !SelectsAHandleElement(sel, ctx, arena, declared))
    return false;
  ClassObject* obj = ctx.GetClassObject(EvalExpr(sel, ctx, arena).ToUint64());
  if (ResolveMethodByDeclaredClass(obj, declared, access->rhs->text, ctx,
                                   info)) {
    return true;
  }
  if (obj == nullptr && report_null) {
    ReportNullHandleCall(access->rhs->text, access->rhs->range.start, ctx);
  }
  return false;
}

bool TryEvalElementObjectMethodCall(const Expr* expr, SimContext& ctx,
                                    Arena& arena, Logic4Vec& out) {
  if (expr == nullptr || expr->kind != ExprKind::kCall) return false;
  InstanceMethodInfo info;
  if (!ResolveElementObjectMethod(expr->lhs, ctx, arena, info, true)) {
    return false;
  }
  out = RunInstanceMethod(info, expr, ctx, arena);
  return true;
}

}  // namespace delta
