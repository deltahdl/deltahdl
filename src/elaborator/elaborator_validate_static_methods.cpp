#include <algorithm>
#include <cstddef>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_classes.h"
#include "elaborator/elaborator_validate_classes_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

static bool IsLiteralTypeOfThis(const Expr* e) {
  return e->kind == ExprKind::kTypeRef && e->lhs &&
         e->lhs->kind == ExprKind::kIdentifier && e->lhs->text == "this";
}

static bool ExprRefsThisOrSuper(const Expr* e) {
  if (!e) return false;
  if (IsLiteralTypeOfThis(e)) return false;
  if (e->kind == ExprKind::kIdentifier &&
      (e->text == "this" || e->text == "super"))
    return true;
  return AnyExprChild(e, ExprRefsThisOrSuper);
}

static bool StmtRefsThisOrSuper(const Stmt* s) {
  if (!s) return false;
  bool found = false;
  ForEachChildExpr(s, [&found](const Expr* e) {
    if (!found) found = ExprRefsThisOrSuper(e);
  });
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    if (found) return;
    found = StmtRefsThisOrSuper(sub);
  });
  return found;
}

static void CollectForHeaderNames(const Stmt* s,
                                  std::unordered_set<std::string_view>& out) {
  for (size_t k = 0; k < s->for_inits.size() && k < s->for_init_types.size();
       ++k) {
    if (s->for_init_types[k].kind == DataTypeKind::kImplicit) continue;
    const Stmt* init = s->for_inits[k];
    if (init && init->lhs && init->lhs->kind == ExprKind::kIdentifier) {
      out.insert(init->lhs->text);
    }
  }
}

std::unordered_set<std::string_view> NamesDeclaredUnder(const Stmt* s) {
  std::unordered_set<std::string_view> declared;
  CollectForHeaderNames(s, declared);
  for (auto v : s->foreach_vars) {
    if (!v.empty()) declared.insert(v);
  }
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    if (sub) CollectBlockItemDeclaredNames(sub, declared);
  });
  return declared;
}

static bool IsAccessThroughAHandle(const Expr* e) {
  if (e->kind != ExprKind::kMemberAccess || e->is_scope_resolution) {
    return false;
  }
  const Expr* base = e->lhs;
  return base == nullptr || base->kind != ExprKind::kIdentifier ||
         (base->text != "this" && base->text != "super");
}

static bool IsAccessThroughAClassScope(const Expr* e) {
  return e->kind == ExprKind::kMemberAccess && e->is_scope_resolution;
}

namespace {

struct InstanceMembers {
  const CompilationUnit* unit = nullptr;
  std::vector<const ClassDecl*> levels;
  std::unordered_set<std::string_view> names;
};

}  // namespace

static bool IsInstanceMember(const ClassMember& member) {
  if (member.is_static || member.is_param) return false;
  return member.kind == ClassMemberKind::kProperty ||
         (member.kind == ClassMemberKind::kMethod &&
          member.method->name != "new");
}

static InstanceMembers InstanceMembersReachedBy(const ClassDecl* cls,
                                                const CompilationUnit* unit) {
  InstanceMembers reached{.unit = unit, .levels = {}, .names = {}};
  std::unordered_set<std::string_view> nearer;
  for (const ClassDecl* at = cls; at != nullptr; at = FindBaseClass(at, unit)) {
    reached.levels.push_back(at);
    for (const ClassMember* member : at->members) {
      if (!IsInstanceMember(*member)) continue;
      const std::string_view kName = member->kind == ClassMemberKind::kMethod
                                         ? member->method->name
                                         : member->name;
      if (!nearer.contains(kName)) reached.names.insert(kName);
    }
    AddClassMemberNames(at, nearer);
  }
  return reached;
}

static bool ScopeNamesInstanceMember(const Expr* access,
                                     const InstanceMembers& members) {
  const std::vector<const ClassDecl*> kChain =
      ClassChainOfScopePrefix(access->lhs, members.unit);
  if (kChain.empty()) return false;
  const OwnedMember kFound =
      FindMemberAndOwner(kChain.back(), access->rhs->text, members.unit);
  return kFound.member != nullptr && IsInstanceMember(*kFound.member) &&
         std::ranges::find(members.levels, kFound.owner) !=
             members.levels.end();
}

static bool BareNameIsInstanceMember(
    const Expr* e, const InstanceMembers& members,
    const std::unordered_set<std::string_view>& locals) {
  return e->kind == ExprKind::kIdentifier && e->scope_prefix.empty() &&
         members.names.contains(e->text) && !locals.contains(e->text);
}

static bool ExprRefsNonStaticMember(
    const Expr* e, const InstanceMembers& members,
    const std::unordered_set<std::string_view>& locals) {
  if (!e) return false;
  if (IsAccessThroughAClassScope(e))
    return ScopeNamesInstanceMember(e, members);
  if (IsAccessThroughAHandle(e)) {
    return ExprRefsNonStaticMember(e->lhs, members, locals);
  }
  if (BareNameIsInstanceMember(e, members, locals)) return true;
  return AnyExprChild(e, [&](const Expr* child) {
    return ExprRefsNonStaticMember(child, members, locals);
  });
}

static bool StmtRefsNonStaticMember(
    const Stmt* s, const InstanceMembers& members,
    const std::unordered_set<std::string_view>& locals) {
  if (!s) return false;
  std::unordered_set<std::string_view> declared = NamesDeclaredUnder(s);
  std::unordered_set<std::string_view> widened;
  if (!declared.empty()) {
    widened = locals;
    widened.insert(declared.begin(), declared.end());
  }
  const std::unordered_set<std::string_view>& scope =
      declared.empty() ? locals : widened;

  bool found = false;
  ForEachChildExpr(s, [&](Expr* const& e) {
    if (found) return;
    found = ExprRefsNonStaticMember(e, members, scope);
  });
  if (found) return true;
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    if (found) return;
    found = StmtRefsNonStaticMember(sub, members, scope);
  });
  return found;
}

static void CheckStaticMethodsForThisSuper(const ClassDecl* cls,
                                           DiagEngine& diag) {
  for (const auto* m : cls->members) {
    if (m->kind != ClassMemberKind::kMethod || !m->is_static) continue;
    const ModuleItem* body = MethodBody(m->method);
    for (const auto* s : body->func_body_stmts) {
      if (StmtRefsThisOrSuper(s)) {
        diag.Error(body->loc,
                   "'this' and 'super' shall not be used in "
                   "a static method",
                   Subclause("8.10"));
        break;
      }
    }
  }
}

std::unordered_set<std::string_view> CollectMethodLocalNames(
    const ModuleItem* method) {
  std::unordered_set<std::string_view> locals;
  for (const auto& arg : method->func_args) {
    if (!arg.name.empty()) locals.insert(arg.name);
    InsertEnumConstantNames(arg.data_type, locals);
  }
  if (method->kind == ModuleItemKind::kFunctionDecl) {
    locals.insert(method->name);
  }
  for (const auto* s : method->func_body_stmts) {
    CollectBlockItemDeclaredNames(s, locals);
  }
  return locals;
}

void ElaboratorClassRules::ValidateNestedClassStaticMethods(
    const ClassDecl* cls) {
  for (const auto* m : cls->members) {
    if (m->kind == ClassMemberKind::kClassDecl) {
      ValidateOneClassStaticMethods(m->nested_class);
    }
  }
}

void ElaboratorClassRules::ValidateOneClassStaticMethods(const ClassDecl* cls) {
  if (!static_method_bodies_checked_.insert(cls).second) return;
  ValidateNestedClassStaticMethods(cls);
  CheckStaticMethodsForThisSuper(cls, diag_);

  const InstanceMembers kMembers = InstanceMembersReachedBy(cls, unit_);
  for (const auto* m : cls->members) {
    if (m->kind != ClassMemberKind::kMethod || !m->is_static) continue;

    const ModuleItem* body = MethodBody(m->method);
    std::unordered_set<std::string_view> locals = CollectMethodLocalNames(body);

    for (const auto* s : body->func_body_stmts) {
      if (StmtRefsNonStaticMember(s, kMembers, locals)) {
        diag_.Error(body->loc,
                    "static method shall not access non-static members",
                    Subclause("8.10"));
        break;
      }
    }
  }
}

void ElaboratorClassRules::ValidateStaticMethodsAmong(
    const std::vector<ModuleItem*>& items) {
  for (const auto* item : items) {
    if (item->kind == ModuleItemKind::kClassDecl) {
      ValidateOneClassStaticMethods(item->class_decl);
    }
  }
}

void ElaboratorClassRules::ValidateStaticMethodBodies(const ModuleDecl* decl) {
  for (const auto* cls : unit_->classes) {
    ValidateOneClassStaticMethods(cls);
  }
  ValidateStaticMethodsAmong(decl->items);
  for (const auto* pkg : unit_->packages) {
    ValidateStaticMethodsAmong(pkg->items);
  }
  for (const auto* prog : unit_->programs) {
    ValidateStaticMethodsAmong(prog->items);
  }
  for (const auto* iface : unit_->interfaces) {
    ValidateStaticMethodsAmong(iface->items);
  }
}

static bool ItemExprRefsThisOrSuper(const ModuleItem* item) {
  return ExprRefsThisOrSuper(item->init_expr) ||
         ExprRefsThisOrSuper(item->assign_lhs) ||
         ExprRefsThisOrSuper(item->assign_rhs);
}

void ElaboratorClassRules::ValidateThisInItem(const ModuleItem* item) {
  bool is_proc = IsProceduralItemKind(item->kind);
  bool in_body = is_proc && StmtRefsThisOrSuper(item->body);
  if (in_body || ItemExprRefsThisOrSuper(item)) {
    diag_.Error(item->loc,
                "'this' has no object to refer to outside a non-static class "
                "method",
                Subclause("8.11"));
    return;
  }
  bool is_func_or_task = item->kind == ModuleItemKind::kFunctionDecl ||
                         item->kind == ModuleItemKind::kTaskDecl;
  if (!is_func_or_task || item->func_body_stmts.empty()) return;
  if (!item->method_class.empty()) return;
  for (const auto* s : item->func_body_stmts) {
    if (StmtRefsThisOrSuper(s)) {
      diag_.Error(item->loc,
                  "'this' has no object to refer to outside a non-static "
                  "class method",
                  Subclause("8.11"));
      return;
    }
  }
}

void ElaboratorClassRules::ValidateThisOutsideModules() {
  for (const auto* item : unit_->cu_items) ValidateThisInItem(item);
  for (const auto* pkg : unit_->packages) {
    for (const auto* item : pkg->items) ValidateThisInItem(item);
  }
}

void ElaboratorClassRules::ValidateThisUsage(const ModuleDecl* decl) {
  for (const auto* item : decl->items) ValidateThisInItem(item);
}

}  // namespace delta
