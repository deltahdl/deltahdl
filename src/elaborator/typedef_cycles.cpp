#include "elaborator/typedef_cycles.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <iterator>
#include <string_view>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/hidden_type_names.h"
#include "elaborator/interface_typedef_forms.h"
#include "elaborator/type_name_paths.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct Holder {
  std::vector<ClassMember*>* class_members = nullptr;
  std::vector<ModuleItem*>* block_items = nullptr;
};

class DeclaredTypes {
 public:
  DeclaredTypes(const CompilationUnit& unit, DiagEngine& diag)
      : scopes_(unit), diag_(diag) {
    for (const PackageDecl* package : unit.packages) {
      const NameScope& scope = scopes_.PackageScope(package->name);
      names_.emplace(&scope, package->name);
      Items(package->items, scope);
    }
    names_.emplace(&scopes_.Unit(), "$unit");
    Items(unit.cu_items, scopes_.Unit());
    for (ClassDecl* cls : unit.classes) Class(*cls);
    for (const std::vector<ModuleDecl*>* decls :
         {&unit.modules, &unit.interfaces, &unit.programs, &unit.checkers}) {
      for (const ModuleDecl* decl : *decls)
        Items(decl->items, scopes_.ModuleScope(*decl));
    }
  }

  void NameHidden(Arena& arena) {
    TypeNameWalk walk(scopes_, definitions_);
    NameHiddenTypes(definitions_, walk, names_, arena);
  }

  void WriteOutInterfaces(Arena& arena) {
    TypeNameWalk walk(scopes_, definitions_);
    WriteOutInterfaceTypedefs(
        {.scopes = scopes_, .definitions = definitions_, .names = names_}, walk,
        arena);
  }

  void BreakCycles() {
    TypeNameWalk walk(scopes_, definitions_);
    for (const TypeDefinition& definition : definitions_.All()) {
      for (TypedefCycle cycle = walk.CycleFrom(definition);
           !cycle.members.empty(); cycle = walk.CycleFrom(definition)) {
        Report(cycle);
      }
    }
  }

 private:
  void Gather(ModuleItem* item, const NameScope& scope, const Holder& holder) {
    if (item == nullptr) return;
    const bool kTypeParameter = item->kind == ModuleItemKind::kParamDecl &&
                                item->data_type.kind == DataTypeKind::kVoid;
    if (item->kind != ModuleItemKind::kTypedef && !kTypeParameter) return;
    if (!kTypeParameter && item->typedef_type.kind == DataTypeKind::kImplicit &&
        item->typedef_type.type_ref_expr == nullptr) {
      definitions_.AddForward(*item, scope);
    } else {
      definitions_.Add({.type = &item->typedef_type,
                        .name = item->name,
                        .loc = item->loc,
                        .scope = &scope,
                        .order = 0,
                        .item = item,
                        .is_parameter = kTypeParameter,
                        .class_members = holder.class_members,
                        .block_items = holder.block_items});
    }
  }

  void Items(const std::vector<ModuleItem*>& items, const NameScope& scope,
             const Holder& holder = {}) {
    for (ModuleItem* item : items) Gather(item, scope, holder);
    for (ModuleItem* item : items) Nested(*item, scope);
  }

  void Nested(ModuleItem& item, const NameScope& scope) {
    switch (item.kind) {
      case ModuleItemKind::kGenerateIf:
        for (ModuleItem* arm = &item; arm != nullptr; arm = arm->gen_else)
          GenerateBlock(arm->gen_body, scope);
        break;
      case ModuleItemKind::kGenerateFor:
        GenerateBlock(item.gen_body, scope);
        break;
      case ModuleItemKind::kGenerateCase:
        for (GenerateCaseItem& choice : item.gen_case_items)
          GenerateBlock(choice.body, scope);
        break;
      case ModuleItemKind::kFunctionDecl:
      case ModuleItemKind::kTaskDecl:
        Statements(item.func_body_stmts, scope);
        break;
      case ModuleItemKind::kClassDecl:
        Class(*item.class_decl);
        break;
      case ModuleItemKind::kNestedModuleDecl:
        Items(item.nested_module_decl->items,
              scopes_.ModuleScope(*item.nested_module_decl));
        break;
      default:
        if (item.body != nullptr) Statements({item.body}, scope);
        break;
    }
  }

  void GenerateBlock(std::vector<ModuleItem*>& items, const NameScope& outer) {
    Items(items, scopes_.OpenGenerateBlock(items, {}, outer),
          {.class_members = nullptr, .block_items = &items});
  }

  void Statements(const std::vector<Stmt*>& stmts, const NameScope& outer) {
    std::vector<Stmt*> written;
    std::ranges::copy_if(stmts, std::back_inserter(written),
                         [](const Stmt* stmt) { return stmt != nullptr; });
    NameScope& locals = scopes_.OpenLocals(outer);
    scopes_.DeclareStmts(written, locals);
    const NameScope& scope = scopes_.KeepLocals(locals);
    for (Stmt* stmt : written) Gather(stmt->decl_item, scope, {});
    for (Stmt* stmt : written) NestedStatement(stmt, scope);
  }

  void NestedStatement(Stmt* stmt, const NameScope& scope) {
    if (stmt == nullptr) return;
    if (stmt->kind == StmtKind::kBlock || stmt->kind == StmtKind::kFork) {
      std::vector<Stmt*> children;
      ForEachChildStmt(stmt,
                       [&children](Stmt* sub) { children.push_back(sub); });
      Statements(children, scope);
      return;
    }
    ForEachChildStmt(
        stmt, [this, &scope](Stmt* sub) { NestedStatement(sub, scope); });
  }

  void Class(ClassDecl& cls) {
    const NameScope& scope = scopes_.ClassScope(cls);
    for (std::size_t i = 0; i < cls.params.size(); ++i) {
      if (cls.type_param_names.contains(cls.params[i].first)) {
        definitions_.Add({.type = &cls.param_types[i],
                          .name = cls.params[i].first,
                          .loc = cls.param_port_locs[i],
                          .scope = &scope,
                          .order = 0,
                          .item = nullptr,
                          .is_parameter = true,
                          .class_members = nullptr,
                          .block_items = nullptr});
      }
    }
    for (ClassMember* member : cls.members)
      Gather(member->typedef_item, scope,
             {.class_members = &cls.members, .block_items = nullptr});
    for (ClassMember* member : cls.members) {
      if (member->method != nullptr) Nested(*member->method, scope);
      if (member->nested_class != nullptr) Class(*member->nested_class);
    }
  }

  void Report(const TypedefCycle& cycle) {
    const std::vector<const TypeDefinition*>& members = cycle.members;
    const auto kBefore = [](const TypeDefinition* a, const TypeDefinition* b) {
      return WrittenBefore(*a, *b);
    };
    const TypeDefinition& last = **std::ranges::max_element(members, kBefore);
    if (cycle.named_too_early != nullptr) {
      ReportNamedTooEarly(*cycle.named_too_early, last);
    } else if (cycle.through_forward) {
      diag_.Error(last.loc,
                  std::format("typedef '{}' does not resolve to a data type",
                              last.name),
                  Subclause("6.18"));
    } else {
      const auto kFirst = std::ranges::min_element(members, kBefore);
      const auto kNext =
          kFirst + 1 == members.end() ? members.begin() : kFirst + 1;
      ReportNamedTooEarly(**kNext, **kFirst);
    }
    DataType resolved;
    resolved.kind = DataTypeKind::kInt;
    resolved.is_signed = true;
    *last.type = std::move(resolved);
    if (last.item != nullptr) last.item->unpacked_dims.clear();
    definitions_.ConformForwardsTo(last);
  }

  void ReportNamedTooEarly(const TypeDefinition& named,
                           const TypeDefinition& writer) {
    diag_.Error(writer.loc,
                std::format("declaration of type '{}' does not precede this "
                            "reference to it",
                            named.name),
                Subclause("6.18"));
  }

  ValueScopes scopes_;
  ScopeNames names_;
  TypeDefinitions definitions_;
  DiagEngine& diag_;
};

}  // namespace

void SettleTypedefNames(const std::vector<CompilationUnit*>& units,
                        Arena& arena, DiagEngine& diag) {
  for (const CompilationUnit* unit : units) {
    DeclaredTypes types(*unit, diag);
    types.BreakCycles();
    types.NameHidden(arena);
    types.WriteOutInterfaces(arena);
  }
}

}  // namespace delta
