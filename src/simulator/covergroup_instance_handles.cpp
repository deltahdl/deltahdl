#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/rtlir.h"
#include "parser/ast_class.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/covergroup_instance.h"
#include "simulator/covergroup_instance_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

namespace {

const CovergroupDecl* PropertyCovergroup(const ClassTypeInfo* type,
                                         std::string_view name,
                                         SimContext& ctx) {
  for (; type != nullptr && type->decl != nullptr; type = type->parent) {
    for (const ClassMember* member : type->decl->members) {
      if (member->kind == ClassMemberKind::kProperty && member->name == name) {
        return CovergroupOfType(member->data_type, ctx);
      }
    }
  }
  return nullptr;
}

const ClassTypeInfo* ClassOfTarget(const Expr* lhs, SimContext& ctx,
                                   Arena& arena, ClassObject*& owner) {
  if (lhs->kind == ExprKind::kIdentifier) {
    owner = ctx.CurrentThis();
    return owner != nullptr ? owner->LevelRunning(ctx.CurrentMethodClass())
                            : nullptr;
  }
  if (lhs->is_scope_resolution) {
    return ctx.FindClassType(lhs->lhs->text);
  }
  owner = ObjectNamed(lhs->lhs, ctx, arena);
  return owner != nullptr ? owner->type : nullptr;
}

CovergroupSite DeclaredSite(std::string key, const Variable* v,
                            SimContext& ctx) {
  const CovergroupDecl* decl = ctx.Covergroups().DeclaredOf(v);
  if (decl == nullptr) return {};
  return {std::move(key), decl, nullptr, ctx.Covergroups().ScopeOf(v)};
}

const CovergroupDecl* CovergroupKeyed(std::string_view key, SimContext& ctx) {
  const ModuleItem* item = ctx.FindLetDecl(key);
  return item == nullptr ? nullptr : item->covergroup;
}

CovergroupSite MemberSite(const Expr* lhs, SimContext& ctx) {
  const StructFieldInfo* field = StructMemberField(lhs, ctx);
  if (field == nullptr) return {};
  return {HierarchicalReferenceName(lhs),
          CovergroupKeyed(field->type_name, ctx), nullptr};
}

CovergroupSite NewSiteOf(const Expr* lhs, SimContext& ctx, Arena& arena) {
  if (lhs->kind != ExprKind::kIdentifier &&
      lhs->kind != ExprKind::kMemberAccess) {
    return DeclaredSite(HierarchicalReferenceName(lhs->base),
                        ResolveLhsVariable(lhs, ctx), ctx);
  }
  ClassObject* owner = nullptr;
  const ClassTypeInfo* cls = ClassOfTarget(lhs, ctx, arena, owner);
  std::string_view name =
      lhs->kind == ExprKind::kIdentifier ? lhs->text : lhs->rhs->text;
  if (owner != nullptr && ctx.Covergroups().Embedded(cls, name) != nullptr) {
    return {CovergroupTable::EmbeddedKey(owner, name),
            ctx.Covergroups().Embedded(owner->type, name), owner};
  }
  if (cls != nullptr) {
    if (const CovergroupDecl* decl = PropertyCovergroup(cls, name, ctx)) {
      return {std::string(name), decl, nullptr};
    }
    if (lhs->kind != ExprKind::kIdentifier) return {};
  }
  CovergroupSite site = DeclaredSite(HierarchicalReferenceName(lhs),
                                     ResolveLhsVariable(lhs, ctx), ctx);
  return site.decl != nullptr ? site : MemberSite(lhs, ctx);
}

Logic4Vec HandleOf(const CovergroupInstance* inst, SimContext& ctx,
                   Arena& arena) {
  return MakeLogic4VecVal(arena, 64, ctx.Covergroups().IdentityOf(inst));
}

bool IsNewCall(const Expr* e) {
  return e != nullptr && e->kind == ExprKind::kCall && e->text == "new";
}

void HoldNewInstance(Variable* v, const CovergroupSite& site, const Expr* init,
                     SimContext& ctx, Arena& arena) {
  if (!IsNewCall(init)) return;
  v->value =
      HandleOf(BuildCovergroupInstance(site, init, ctx, arena), ctx, arena);
}

const CovergroupDecl* CovergroupSeenFrom(std::string_view scope,
                                         const DataType& type,
                                         SimContext& ctx) {
  if (type.scope_name.empty()) {
    for (std::string key : ctx.PackageScopedKeys(scope, type.type_name)) {
      key.replace(key.find('.'), 1, "::");
      if (const CovergroupDecl* decl = CovergroupKeyed(key, ctx)) return decl;
    }
  }
  return CovergroupOfType(type, ctx);
}

}  // namespace

void CreateCovergroupForVar(std::string_view name, const RtlirVariable& var,
                            Variable* v, SimContext& ctx, Arena& arena) {
  ctx.Covergroups().DeclareInScope(
      v, var.covergroup,
      {ctx.ActiveInstancePrefix(),
       {var.gen_block_prefixes.begin(), var.gen_block_prefixes.end()},
       var.gen_block_consts,
       GenBlockName(var.gen_block_path),
       {}});
  HoldNewInstance(v, DeclaredSite(std::string(name), v, ctx), var.init_expr,
                  ctx, arena);
}

const CovergroupDecl* CovergroupOfType(const DataType& type, SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed) return nullptr;
  std::string key =
      type.scope_name.empty()
          ? std::string(type.type_name)
          : std::format("{}::{}", type.scope_name, type.type_name);
  return CovergroupKeyed(key, ctx);
}

bool TryCreateCovergroupLocal(const DataType& type, const Expr* init,
                              Variable* v, SimContext& ctx, Arena& arena) {
  const CovergroupDecl* decl = CovergroupOfType(type, ctx);
  if (decl == nullptr) return false;
  ctx.Covergroups().Declare(v, decl);
  v->value = MakeLogic4VecVal(arena, 64, 0);
  HoldNewInstance(v, {std::string(decl->name), decl, nullptr}, init, ctx,
                  arena);
  return true;
}

void RegisterUnitCovergroups(const std::vector<ModuleItem*>& items,
                             std::string_view scope, SimContext& ctx) {
  for (ModuleItem* item : items) {
    if (item->kind != ModuleItemKind::kCovergroupDecl) continue;
    std::string_view key = item->name;
    if (!scope.empty()) {
      key = *ctx.GetArena().Create<std::string>(std::string(scope) +
                                                "::" + std::string(item->name));
      ctx.Covergroups().RecordPackage(item->covergroup, scope);
    }
    ctx.RegisterLetDecl(key, item);
  }
}

void ConstructScopeCovergroup(const ModuleItem& item, std::string_view scope,
                              SimContext& ctx, Arena& arena) {
  if (item.kind != ModuleItemKind::kVarDecl) return;
  const CovergroupDecl* decl = CovergroupSeenFrom(scope, item.data_type, ctx);
  if (decl == nullptr) return;
  const std::string& key =
      *arena.Create<std::string>(std::format("{}.{}", scope, item.name));
  Variable* v = ctx.FindVariable(key);
  ctx.Covergroups().DeclareInScope(v, decl, GenBlockSubroutineScope{});
  if (!item.unpacked_dims.empty()) return;
  v->is_4state = false;
  v->value = MakeLogic4VecVal(arena, 64, 0);
  const Expr* init = item.init_expr;
  if (IsNewCall(init)) {
    HoldNewInstance(v, DeclaredSite(key, v, ctx), init, ctx, arena);
  } else if (init != nullptr) {
    v->value =
        MakeLogic4VecVal(arena, 64, EvalExpr(init, ctx, arena).ToUint64());
  }
  if (decl->event.kind == CoverageEventKind::kClocking)
    StartHeldSampling(*decl, key, ctx, arena);
}

std::optional<Logic4Vec> CovergroupPropertyNew(const ClassTypeInfo* type,
                                               std::string_view name,
                                               const Expr* init,
                                               SimContext& ctx, Arena& arena) {
  const CovergroupDecl* decl = PropertyCovergroup(type, name, ctx);
  if (decl == nullptr) return std::nullopt;
  return HandleOf(BuildCovergroupInstance({std::string(name), decl, nullptr},
                                          init, ctx, arena),
                  ctx, arena);
}

bool TryCovergroupNewAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  const Expr* rhs = stmt->rhs;
  if (!IsNewCall(rhs)) return false;
  CovergroupSite site = NewSiteOf(stmt->lhs, ctx, arena);
  if (site.decl == nullptr) return false;
  CovergroupInstance* inst = BuildCovergroupInstance(site, rhs, ctx, arena);
  if (site.owner == nullptr) {
    PerformBlockingAssign(stmt->lhs, HandleOf(inst, ctx, arena), ctx, arena);
  }
  return true;
}

}  // namespace delta
