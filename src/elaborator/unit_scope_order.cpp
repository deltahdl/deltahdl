#include "elaborator/unit_scope_order.h"

#include <algorithm>
#include <format>
#include <string_view>
#include <tuple>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_validate_internal.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

bool PrecedesInText(SourceLoc a, SourceLoc b) {
  return std::tie(a.file_id, a.line, a.column) <
         std::tie(b.file_id, b.line, b.column);
}

static bool IsDataItem(const ModuleItem* item) {
  return item->kind == ModuleItemKind::kVarDecl ||
         item->kind == ModuleItemKind::kNetDecl;
}

bool UnitDeclaresData(const CompilationUnit* unit, std::string_view name,
                      SourceLoc reference) {
  for (const auto* item : unit->cu_items) {
    if (IsDataItem(item) && item->name == name &&
        PrecedesInText(item->loc, reference)) {
      return true;
    }
  }
  return false;
}

const ModuleItem* UnitNetBefore(const CompilationUnit* unit,
                                std::string_view name, SourceLoc reference) {
  for (const ModuleItem* item : unit->cu_items) {
    if (item->kind == ModuleItemKind::kNetDecl && item->name == name &&
        PrecedesInText(item->loc, reference)) {
      return item;
    }
  }
  return nullptr;
}

bool UnitDataDeclaredOnlyAfter(const CompilationUnit* unit,
                               std::string_view name, SourceLoc reference) {
  bool declared_after = false;
  for (const auto* item : unit->cu_items) {
    if (item->name != name) continue;
    if (PrecedesInText(item->loc, reference)) return false;
    if (IsDataItem(item)) declared_after = true;
  }
  return declared_after;
}

std::vector<ModuleItem*> UnitItemsBefore(const CompilationUnit* unit,
                                         SourceLoc reference) {
  std::vector<ModuleItem*> before;
  for (auto* item : unit->cu_items) {
    if (PrecedesInText(item->loc, reference)) before.push_back(item);
  }
  return before;
}

namespace {

void CollectUnitScopedInExpr(const Expr* e, std::vector<const Expr*>& out) {
  if (e == nullptr) return;
  if (e->kind == ExprKind::kIdentifier && e->scope_prefix == "$unit") {
    out.push_back(e);
  }
  ForEachExprChild(e,
                   [&](const Expr* sub) { CollectUnitScopedInExpr(sub, out); });
}

void CollectUnitScopedInType(const DataType& type,
                             std::vector<const Expr*>& out) {
  CollectUnitScopedInExpr(type.written_type_ref, out);
}

void CollectUnitScopedInItemTypes(const ModuleItem& item,
                                  std::vector<const Expr*>& out) {
  CollectUnitScopedInType(item.data_type, out);
  CollectUnitScopedInType(item.typedef_type, out);
  CollectUnitScopedInType(item.return_type, out);
  for (const FunctionArg& arg : item.func_args) {
    CollectUnitScopedInType(arg.data_type, out);
  }
}

void CollectUnitScopedInStmt(const Stmt* s, std::vector<const Expr*>& out) {
  if (s == nullptr) return;
  if (s->kind == StmtKind::kVarDecl) {
    CollectUnitScopedInType(s->var_decl_type, out);
  }
  if (s->kind == StmtKind::kBlockItemDecl) {
    CollectUnitScopedInItemTypes(*s->decl_item, out);
  }
  ForEachChildExpr(s, [&](const Expr* e) { CollectUnitScopedInExpr(e, out); });
  ForEachChildStmt(
      s, [&](Stmt* const& sub) { CollectUnitScopedInStmt(sub, out); });
}

bool DeclaresEnumMember(const ModuleItem* item, std::string_view name) {
  bool found = false;
  ForEachEnumTypeOfItem(item, [&](std::string_view, const DataType& type) {
    for (const auto& member : type.enum_members) {
      if (member.name == name) found = true;
    }
  });
  return found;
}

struct UnitNameSearch {
  const Expr* ref;
  bool declared_after = false;

  bool Names(std::string_view name, SourceLoc loc, bool any_order) {
    if (name != ref->text) return false;
    if (any_order || PrecedesInText(loc, ref->range.start)) return true;
    declared_after = true;
    return false;
  }
};

bool FindsUnitDeclaration(UnitNameSearch& search, const CompilationUnit* unit) {
  for (const auto* item : unit->cu_items) {
    bool is_subroutine = item->kind == ModuleItemKind::kTaskDecl ||
                         item->kind == ModuleItemKind::kFunctionDecl ||
                         item->kind == ModuleItemKind::kDpiImport;
    if (search.Names(item->name, item->loc, is_subroutine)) return true;
    if (DeclaresEnumMember(item, search.ref->text) &&
        search.Names(search.ref->text, item->loc, false))
      return true;
  }
  for (const auto* cls : unit->classes) {
    if (search.Names(cls->name, cls->range.start, false)) return true;
  }
  return false;
}

void CheckUnitScopedName(const Expr* ref, const CompilationUnit* unit,
                         DiagEngine& diag) {
  UnitNameSearch search{ref};
  if (FindsUnitDeclaration(search, unit)) return;
  diag.Error(ref->range.start,
             search.declared_after
                 ? std::format("'$unit::{}' precedes its declaration in the "
                               "compilation unit",
                               ref->text)
                 : std::format("undeclared identifier '$unit::{}'", ref->text),
             Subclause("3.12.1"));
}

}  // namespace

static bool DeclaresUnitConstant(const ModuleItem* item,
                                 std::string_view name) {
  return (item->kind == ModuleItemKind::kParamDecl && item->name == name) ||
         DeclaresEnumMember(item, name);
}

bool UnitDeclaresConstant(const CompilationUnit* unit, std::string_view name,
                          SourceLoc reference) {
  return std::ranges::any_of(unit->cu_items, [&](const ModuleItem* item) {
    return DeclaresUnitConstant(item, name) &&
           PrecedesInText(item->loc, reference);
  });
}

bool UnitConstantDeclaredOnlyAfter(const CompilationUnit* unit,
                                   std::string_view name, SourceLoc reference) {
  bool declared_after = false;
  for (const auto* item : unit->cu_items) {
    bool declares_constant = DeclaresUnitConstant(item, name);
    if (item->name != name && !declares_constant) continue;
    if (PrecedesInText(item->loc, reference)) return false;
    if (declares_constant) declared_after = true;
  }
  return declared_after;
}

bool ModuleDeclaresName(const ModuleDecl* decl, std::string_view name) {
  return std::ranges::any_of(
             decl->params,
             [name](const auto& param) { return param.first == name; }) ||
         std::ranges::any_of(
             decl->ports,
             [name](const PortDecl& port) { return port.name == name; }) ||
         std::ranges::any_of(decl->items, [name](const ModuleItem* item) {
           return item->name == name || DeclaresEnumMember(item, name);
         });
}

void ReportUnitScopedReferences(const std::vector<ModuleItem*>& items,
                                const CompilationUnit* unit, DiagEngine& diag) {
  std::vector<const Expr*> refs;
  for (const auto* item : items) {
    CollectUnitScopedInStmt(item->body, refs);
    for (const auto* s : item->func_body_stmts) {
      CollectUnitScopedInStmt(s, refs);
    }
    CollectUnitScopedInExpr(item->assign_lhs, refs);
    CollectUnitScopedInExpr(item->assign_rhs, refs);
    CollectUnitScopedInExpr(item->init_expr, refs);
    CollectUnitScopedInItemTypes(*item, refs);
  }
  for (const auto* ref : refs) CheckUnitScopedName(ref, unit, diag);
}

void ReportReferencesBeforePackages(const CompilationUnit* unit,
                                    DiagEngine& diag) {
  for (const ScopePrefix& prefix : unit->scope_prefixes) {
    for (const PackageDecl* pkg : unit->packages) {
      if (pkg->name != prefix.name ||
          PrecedesInText(pkg->range.start, prefix.loc)) {
        continue;
      }
      diag.Error(prefix.loc,
                 std::format("reference to package '{}', which is declared "
                             "after the reference; a package must be compiled "
                             "before any reference to it",
                             prefix.name),
                 Subclause("3.12"));
      break;
    }
  }
}

}  // namespace delta
