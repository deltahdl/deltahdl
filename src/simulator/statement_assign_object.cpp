#include <cstdint>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_element_assoc.h"
#include "simulator/eval_class_sync.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_struct_property.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

bool TryAssocCopyAssign(const Stmt* stmt, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  if (!FindAssocArrayOfBase(stmt->lhs, ctx, arena)) return false;
  auto* src = FindAssocArrayOfBase(stmt->rhs, ctx, arena);
  if (!src) return false;
  ClassObject* owner = nullptr;
  auto* dst = FindWrittenAssocArrayOfBase(stmt->lhs, ctx, arena, &owner);
  ReplaceAssocContents({.base = stmt->lhs, .array = dst, .owner = owner}, *src,
                       ctx);
  return true;
}

bool TryAssocMapAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (stmt->lhs->kind != ExprKind::kIdentifier) return false;
  auto* dst = ctx.FindAssocArray(stmt->lhs->text);
  if (!dst) return false;
  AssocArrayObject mapped;
  if (!TryCollectAssocMapResult(stmt->rhs, ctx, arena, mapped)) return false;
  ReplaceAssocContents({.base = stmt->lhs, .array = dst, .owner = nullptr},
                       mapped, ctx);
  return true;
}

static AssocArrayObject* AssocLiteralTarget(const Expr* lhs, SimContext& ctx,
                                            Arena& arena, ClassObject** owner) {
  if (lhs->kind == ExprKind::kSelect)
    return ElementAssocOfSelect(lhs, ctx, arena, true);
  return FindWrittenAssocArrayOfBase(lhs, ctx, arena, owner);
}

bool TryAssocLiteralAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  const Expr* pattern = UnwrapTypedPattern(stmt->rhs);
  if (pattern->kind != ExprKind::kAssignmentPattern ||
      pattern->pattern_keys.empty())
    return false;
  ClassObject* owner = nullptr;
  auto* aa = AssocLiteralTarget(stmt->lhs, ctx, arena, &owner);
  if (!aa) return false;
  aa->int_data.clear();
  aa->str_data.clear();
  aa->int_element_queues.clear();
  aa->str_element_queues.clear();
  aa->int_element_assocs.clear();
  aa->str_element_assocs.clear();
  InitAssocFromDeclInit(pattern, aa, ctx, arena);
  AnnounceAssocChange({.base = stmt->lhs, .array = aa, .owner = owner}, ctx);
  return true;
}

bool NamesBuiltInWeakReference(std::string_view class_type,
                               const SimContext& ctx) {
  return BuiltinClassNamed(class_type, ctx) == "weak_reference";
}

uint64_t ReferentActual(const Expr* call, SimContext& ctx, Arena& arena) {
  if (call->args.empty()) {
    ctx.GetDiag().Error(call->range.start,
                        "weak_reference is given no object to refer to",
                        Subclause("G.7"));
    return kNullClassHandle;
  }
  return EvalExpr(call->args[0], ctx, arena).ToUint64();
}

Logic4Vec EvalWeakReferenceNew(const Expr* call, SimContext& ctx,
                               Arena& arena) {
  return MakeLogic4VecVal(
      arena, 64,
      ctx.AllocateWeakReference(ReferentActual(call, ctx, arena), arena));
}

static bool IsConstructorCall(const Expr* rhs) {
  return rhs->kind == ExprKind::kCall && rhs->text == "new" &&
         (rhs->has_arg_list || rhs->args.empty());
}

bool TryWeakReferenceNewAssign(const Stmt* stmt, SimContext& ctx,
                               Arena& arena) {
  if (!IsConstructorCall(stmt->rhs) ||
      BuiltinClassDeclaredFor(stmt->lhs, ctx) != "weak_reference")
    return false;
  PerformBlockingAssign(stmt->lhs, EvalWeakReferenceNew(stmt->rhs, ctx, arena),
                        ctx, arena);
  return true;
}

Logic4Vec NewHandleForVariable(std::string_view name,
                               std::string_view class_type, const Expr* call,
                               SimContext& ctx, Arena& arena) {
  return NamesBuiltInWeakReference(class_type, ctx)
             ? EvalWeakReferenceNew(call, ctx, arena)
             : NewObjectForVariable(name, class_type, call, ctx, arena);
}

static std::string_view ClassNewTargetKey(const Expr* lhs, Arena& arena) {
  if (lhs->kind == ExprKind::kIdentifier) return lhs->text;
  if (lhs->kind != ExprKind::kMemberAccess) return {};
  if (!lhs->is_scope_resolution) {
    return *arena.Create<std::string>(HierarchicalReferenceName(lhs));
  }
  if (!lhs->lhs || lhs->lhs->kind != ExprKind::kIdentifier || !lhs->rhs ||
      lhs->rhs->kind != ExprKind::kIdentifier)
    return {};
  return *arena.Create<std::string>(std::string(lhs->lhs->text) + "." +
                                    std::string(lhs->rhs->text));
}

static bool NameHoldsAnArray(std::string_view name, SimContext& ctx) {
  return ctx.FindArrayInfo(name) != nullptr || ctx.FindQueue(name) != nullptr ||
         ctx.FindAssocArray(name) != nullptr;
}

bool TryClassNewAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (!stmt->rhs || stmt->rhs->kind != ExprKind::kCall) return false;
  if (stmt->rhs->text != "new") return false;
  if (!stmt->lhs) return false;
  std::string_view target = ClassNewTargetKey(stmt->lhs, arena);
  if (target.empty()) return false;
  auto type_name = ctx.GetVariableClassType(target);
  if (type_name.empty()) return false;
  if (NameHoldsAnArray(target, ctx)) return false;

  Logic4Vec handle =
      NewHandleForVariable(target, type_name, stmt->rhs, ctx, arena);
  auto* var = ctx.FindVariable(target);
  if (var) {
    var->value = handle;
    var->NotifyWatchers();
  }
  return true;
}

struct MemberNewBase {
  const ClassTypeInfo* cls = nullptr;
  const ClassObject* obj = nullptr;
};

static MemberNewBase MemberNewBaseClass(const Expr* base_expr,
                                        std::string_view field, SimContext& ctx,
                                        Arena& arena) {
  std::string_view base = base_expr->kind == ExprKind::kMemberAccess
                              ? ScopedClassKey(base_expr, arena)
                              : base_expr->text;
  auto base_type = ctx.GetVariableClassType(base);
  if (!base_type.empty() && !ClassMemberHides(base, ctx)) {
    const Variable* var = ctx.FindVariable(base);
    const ClassObject* obj =
        var != nullptr ? ctx.GetClassObject(var->value.ToUint64()) : nullptr;
    return {ctx.FindClassType(base_type), obj};
  }
  const auto* cls = ctx.FindClassType(base);
  if (cls == nullptr) {
    const ClassObject* obj =
        ctx.GetClassObject(EvalExpr(base_expr, ctx, arena).ToUint64());
    return obj != nullptr ? MemberNewBase{obj->type, obj} : MemberNewBase{};
  }
  const ClassTypeInfo* declarer = cls->StaticPropertyDeclarer(field);
  if (declarer == nullptr) return {};
  return {declarer, nullptr};
}

bool TryMemberClassNewAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (!stmt->rhs || stmt->rhs->kind != ExprKind::kCall) return false;
  if (stmt->rhs->text != "new") return false;
  if (!stmt->lhs || stmt->lhs->kind != ExprKind::kMemberAccess) return false;
  if (!stmt->lhs->rhs || stmt->lhs->rhs->kind != ExprKind::kIdentifier)
    return false;
  MemberNewBase base =
      MemberNewBaseClass(stmt->lhs->lhs, stmt->lhs->rhs->text, ctx, arena);
  if (base.cls == nullptr ||
      PropertyIsArray(base.cls, stmt->lhs->rhs->text, ctx))
    return false;
  auto field_type =
      PropertyClassName(base.obj, base.cls, stmt->lhs->rhs->text, ctx);
  if (field_type.empty()) return false;
  auto handle =
      EvalClassNew(field_type, stmt->rhs, ctx, arena, stmt->rhs->range.start);
  WriteStructField(stmt->lhs, handle, ctx);
  return true;
}

static Logic4Vec NewObjectForMember(const StructFieldInfo& field,
                                    const Expr* call, SimContext& ctx,
                                    Arena& arena) {
  if (BuiltinSyncKindOf(field.type_name, ctx) != SyncKind::kNone)
    return NewContainedSyncObject(call, field.type_name, ctx, arena);
  const ClassTypeInfo* cls = StructMemberClass(field, ctx);
  if (cls == ctx.FindClassType(field.type_name))
    return EvalClassNew(field.type_name, call, ctx, arena, call->range.start);
  return NewObjectForVariable({}, cls->name, call, ctx, arena);
}

bool TryStructMemberClassNewAssign(const Stmt* stmt, SimContext& ctx,
                                   Arena& arena) {
  if (stmt->rhs->kind != ExprKind::kCall || stmt->rhs->text != "new" ||
      stmt->lhs->kind != ExprKind::kMemberAccess ||
      stmt->lhs->is_scope_resolution) {
    return false;
  }
  const StructFieldInfo* field = StructMemberField(stmt->lhs, ctx);
  if (field == nullptr || field->is_dynamic) return false;
  PerformBlockingAssign(
      stmt->lhs, NewObjectForMember(*field, stmt->rhs, ctx, arena), ctx, arena);
  return true;
}

}  // namespace delta
