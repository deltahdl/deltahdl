#include "elaborator/unit_scope_order.h"

#include <algorithm>
#include <format>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/compilation_unit_set.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_scope_rules_names.h"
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

static void AppendUnitScopedData(const CompilationUnit& unit,
                                 std::vector<Expr*>& names) {
  std::unordered_set<std::string_view> declared;
  for (const ModuleItem* item : unit.cu_items) {
    if (IsDataItem(item) || item->kind == ModuleItemKind::kParamDecl)
      declared.insert(item->name);
  }
  for (Expr* name : unit.unit_scoped_names) {
    if (declared.contains(name->text)) names.push_back(name);
  }
}

std::vector<Expr*> UnitScopedData(const CompilationUnitSet& units,
                                  const CompilationUnit& whole) {
  std::vector<Expr*> names;
  if (units.units.empty()) AppendUnitScopedData(whole, names);
  for (const CompilationUnit* unit : units.units)
    AppendUnitScopedData(*unit, names);
  return names;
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

void CollectUnitScopedInParamPorts(
    const std::vector<std::pair<std::string_view, Expr*>>& params,
    const std::vector<DataType>& types, std::vector<const Expr*>& out) {
  for (const auto& param : params) CollectUnitScopedInExpr(param.second, out);
  for (const DataType& type : types) {
    CollectUnitScopedInExpr(type.written_type_ref != nullptr
                                ? type.written_type_ref
                                : type.type_ref_expr,
                            out);
  }
}

void CollectUnitScopedInClass(const ClassDecl& cls,
                              std::vector<const Expr*>& out);

void CollectUnitScopedInItem(const ModuleItem& item,
                             std::vector<const Expr*>& out) {
  CollectUnitScopedInStmt(item.body, out);
  for (const auto* s : item.func_body_stmts) CollectUnitScopedInStmt(s, out);
  CollectUnitScopedInExpr(item.assign_lhs, out);
  CollectUnitScopedInExpr(item.assign_rhs, out);
  CollectUnitScopedInExpr(item.init_expr, out);
  CollectUnitScopedInExpr(item.gen_cond, out);
  CollectUnitScopedInStmt(item.gen_init, out);
  CollectUnitScopedInStmt(item.gen_step, out);
  for (const GenerateCaseItem& case_item : item.gen_case_items) {
    for (const Expr* pattern : case_item.patterns) {
      CollectUnitScopedInExpr(pattern, out);
    }
  }
  CollectUnitScopedInItemTypes(item, out);
  for (const FunctionArg& arg : item.func_args) {
    CollectUnitScopedInExpr(arg.default_value, out);
  }
  if (item.class_decl != nullptr) {
    CollectUnitScopedInClass(*item.class_decl, out);
  }
}

void CollectUnitScopedInClass(const ClassDecl& cls,
                              std::vector<const Expr*>& out) {
  CollectUnitScopedInParamPorts(cls.params, cls.param_types, out);
  for (const Expr* arg : cls.extends_args) CollectUnitScopedInExpr(arg, out);
  for (const ClassMember* member : cls.members) {
    CollectUnitScopedInExpr(member->init_expr, out);
    CollectUnitScopedInType(member->data_type, out);
    if (member->method != nullptr) {
      CollectUnitScopedInItem(*member->method, out);
    }
    if (member->typedef_item != nullptr) {
      CollectUnitScopedInItem(*member->typedef_item, out);
    }
    if (member->nested_class != nullptr) {
      CollectUnitScopedInClass(*member->nested_class, out);
    }
  }
}

void CollectUnitScopedInItems(const std::vector<ModuleItem*>& items,
                              std::vector<const Expr*>& out) {
  for (const ModuleItem* item : items) {
    ForEachItemAndGenerateDescendant(item, [&](const ModuleItem* nested) {
      CollectUnitScopedInItem(*nested, out);
    });
  }
}

void CheckUnitScopedNames(const std::vector<const Expr*>& refs,
                          const CompilationUnit* unit, DiagEngine& diag) {
  for (const auto* ref : refs) CheckUnitScopedName(ref, unit, diag);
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
             [name](const PortDecl& port) { return port.Declares(name); }) ||
         std::ranges::any_of(decl->items, [name](const ModuleItem* item) {
           return item->name == name || DeclaresEnumMember(item, name);
         });
}

void ReportUnitScopedReferences(const ModuleDecl& decl,
                                const CompilationUnit* unit, DiagEngine& diag) {
  std::vector<const Expr*> refs;
  CollectUnitScopedInParamPorts(decl.params, decl.param_types, refs);
  for (const PortDecl& port : decl.ports) {
    CollectUnitScopedInType(port.data_type, refs);
    CollectUnitScopedInExpr(port.default_value, refs);
  }
  CollectUnitScopedInItems(decl.items, refs);
  CheckUnitScopedNames(refs, unit, diag);
}

void ReportUnitScopedReferences(const CompilationUnit* unit, DiagEngine& diag) {
  std::vector<const Expr*> refs;
  CollectUnitScopedInItems(unit->cu_items, refs);
  for (const ClassDecl* cls : unit->classes) {
    CollectUnitScopedInClass(*cls, refs);
  }
  CheckUnitScopedNames(refs, unit, diag);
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

static std::string ImportFault(const CompilationUnit& unit,
                               const ModuleItem& item) {
  const std::string_view kName = item.import_item.package_name;
  if (!PackageDeclared(&unit, kName)) {
    return std::format(
        "import from unknown package '{}'; the package must be declared before "
        "any scope that imports from it",
        kName);
  }
  for (const PackageDecl* pkg : unit.packages) {
    if (pkg->name != kName) continue;
    if (!PrecedesInText(pkg->range.start, item.loc)) {
      return std::format(
          "import from package '{}', which is declared after the scope "
          "importing it; a package must be declared before any scope that "
          "imports from it",
          kName);
    }
    if (PrecedesInText(item.loc, pkg->range.end)) {
      return std::format(
          "package '{}' imports from itself; a package must be declared before "
          "any scope that imports from it",
          kName);
    }
  }
  return {};
}

bool ImportsACompiledPackage(const CompilationUnit& unit,
                             const ModuleItem& item) {
  return ImportFault(unit, item).empty();
}

namespace {

class ImportOrderWalk {
 public:
  ImportOrderWalk(const CompilationUnit& unit, DiagEngine& diag)
      : unit_(unit), diag_(diag) {}

  void WalkItems(const std::vector<ModuleItem*>& items) {
    for (const ModuleItem* top : items) {
      ForEachItemAndGenerateDescendant(
          top, [this](const ModuleItem* item) { WalkItem(*item); });
    }
  }

  void WalkClass(const ClassDecl* cls) {
    ForEachClassBodyItem(
        cls, [this](const ModuleItem* method) { WalkBodies(*method); });
  }

 private:
  void Check(const ModuleItem& item) {
    const std::string kFault = ImportFault(unit_, item);
    if (!kFault.empty()) diag_.Error(item.loc, kFault, Subclause("26.3"));
  }

  void WalkStmt(const Stmt* stmt) {
    if (stmt == nullptr) return;
    if (stmt->kind == StmtKind::kBlockItemDecl &&
        stmt->decl_item->kind == ModuleItemKind::kImportDecl) {
      Check(*stmt->decl_item);
    }
    ForEachChildStmt(stmt, [this](const Stmt* sub) { WalkStmt(sub); });
  }

  void WalkBodies(const ModuleItem& item) {
    for (const Stmt* stmt :
         {item.body, item.assert_pass_stmt, item.assert_fail_stmt}) {
      WalkStmt(stmt);
    }
    for (const Stmt* stmt : item.func_body_stmts) WalkStmt(stmt);
  }

  void WalkItem(const ModuleItem& item) {
    if (item.kind == ModuleItemKind::kImportDecl) Check(item);
    WalkBodies(item);
    WalkClass(item.class_decl);
    if (item.nested_module_decl != nullptr)
      WalkItems(item.nested_module_decl->items);
  }

  const CompilationUnit& unit_;
  DiagEngine& diag_;
};

}  // namespace

void ReportImportsBeforePackages(const CompilationUnit& unit,
                                 DiagEngine& diag) {
  ImportOrderWalk walk(unit, diag);
  for (const PackageDecl* pkg : unit.packages) walk.WalkItems(pkg->items);
  walk.WalkItems(unit.cu_items);
  for (const ClassDecl* cls : unit.classes) walk.WalkClass(cls);
  for (const auto* decls :
       {&unit.modules, &unit.interfaces, &unit.programs, &unit.checkers}) {
    for (const ModuleDecl* decl : *decls) walk.WalkItems(decl->items);
  }
}

}  // namespace delta
