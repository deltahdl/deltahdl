#include "elaborator/typedef_cycles.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <iterator>
#include <memory>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/given_type_names.h"
#include "elaborator/hidden_type_names.h"
#include "elaborator/interface_typedef_forms.h"
#include "elaborator/own_type_names.h"
#include "elaborator/second_type_names.h"
#include "elaborator/type_name_paths.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/type_naming.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using ScopeCounts = std::unordered_map<std::string_view, std::size_t>;
using NameSet = std::unordered_set<std::string_view>;

class DeclaredTypes {
 public:
  DeclaredTypes(CompilationUnit& unit, DiagEngine& diag)
      : unit_(unit), scopes_(unit), diag_(diag) {
    for (PackageDecl* package : unit.packages) {
      const NameScope& scope = scopes_.PackageScope(package->name);
      names_.emplace(&scope, package->name);
      Items(package->items, scope);
    }
    names_.emplace(&scopes_.Unit(), "$unit");
    Items(unit.cu_items, scopes_.Unit());
    for (ClassDecl* cls : unit.classes) Class(*cls);
    for (const std::vector<ModuleDecl*>* decls :
         {&unit.modules, &unit.interfaces, &unit.programs, &unit.checkers}) {
      for (ModuleDecl* decl : *decls) Module(*decl);
    }
  }

  void CountScopes(ScopeCounts& declaring) const {
    definitions_.CountScopes(declaring);
  }

  void AddClassNames(const ScopeCounts& declaring, NameSet& class_names) {
    TypeNameWalk walk(scopes_, definitions_);
    for (const ClassDecl* cls : classes_) class_names.insert(cls->name);
    for (const TypeDefinition& definition : definitions_.All()) {
      if (declaring.at(definition.name) > 1 && walk.NamesClass(definition))
        class_names.insert(definition.name);
    }
  }

  void GiveOwnNames(const ScopeCounts& declaring, const NameSet& class_names,
                    OwnTypeNames& names) {
    TypeNameWalk walk(scopes_, definitions_);
    for (const TypeDefinition& definition : definitions_.All()) {
      if (definition.item != nullptr && !definition.is_parameter &&
          declaring.at(definition.name) > 1 &&
          class_names.contains(definition.name) && !walk.NamesClass(definition))
        names.Give(definition);
    }
    for (const ClassDecl* cls : classes_) {
      names.KeepIn(scopes_.ClassScope(*cls));
      for (const auto& [kName, kValue] : cls->params) {
        if (cls->type_param_names.contains(kName) && declaring.at(kName) > 1)
          names.Give(*cls, kName);
      }
    }
  }

  void NameUsesOfOwn(OwnTypeNames& names) {
    TypeNameWalk walk(scopes_, definitions_);
    names.NameUses(unit_, scopes_, walk);
  }

  void NameOwn(const OwnTypeNames& names) const {
    names.NameTypedefs(definitions_);
    for (ClassDecl* cls : classes_) {
      names.NameParameters(*cls);
      names.NameMembers(*cls);
    }
  }

  bool NameHidden(Arena& arena) {
    TypeNameWalk walk(scopes_, definitions_);
    SecondTypeNames second_names(lists_, names_, arena);
    const TypeNamingTools kTools{.walk = walk,
                                 .names = names_,
                                 .second_names = second_names,
                                 .arena = arena};
    NameHiddenTypes(definitions_, kTools);
    NameGivenTypes(unit_, scopes_, definitions_, kTools);
    second_names.PutInPlace();
    return second_names.AnyGiven();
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
  void Gather(ModuleItem* item, const NameScope& scope) {
    if (item == nullptr) return;
    const bool kTypeParameter = item->kind == ModuleItemKind::kParamDecl &&
                                item->data_type.kind == DataTypeKind::kVoid;
    if (item->kind != ModuleItemKind::kTypedef && !kTypeParameter) return;
    if (!kTypeParameter && IsForwardTypedef(*item)) {
      definitions_.AddForward(*item, scope);
    } else {
      definitions_.Add({.type = &item->typedef_type,
                        .name = item->name,
                        .loc = item->loc,
                        .scope = &scope,
                        .order = 0,
                        .item = item,
                        .is_parameter = kTypeParameter});
    }
  }

  template <typename Decl>
  void TypeParameters(Decl& decl, const NameScope& scope) {
    for (std::size_t i = 0; i < decl.params.size(); ++i) {
      if (decl.type_param_names.contains(decl.params[i].first)) {
        definitions_.Add({.type = &decl.param_types[i],
                          .name = decl.params[i].first,
                          .loc = decl.param_port_locs[i],
                          .scope = &scope,
                          .order = 0,
                          .item = nullptr,
                          .is_parameter = true});
      }
    }
  }

  void Module(ModuleDecl& decl) {
    const NameScope& scope = scopes_.ModuleScope(decl);
    TypeParameters(decl, scope);
    Items(decl.items, scope);
    lists_[&scope].items_above_ports = &decl.items_above_ports;
  }

  void Items(std::vector<ModuleItem*>& items, const NameScope& scope) {
    lists_[&scope].items = &items;
    for (ModuleItem* item : items) Gather(item, scope);
    for (ModuleItem* item : items) Nested(*item, scope);
  }

  void Nested(ModuleItem& item, const NameScope& scope) {
    switch (item.kind) {
      case ModuleItemKind::kGenerateIf:
        for (ModuleItem* arm = &item; arm != nullptr; arm = arm->gen_else)
          GenerateBlock(arm->gen_body, scope);
        break;
      case ModuleItemKind::kGenerateFor:
        Items(item.gen_body,
              scopes_.OpenGenerateBlock(item.gen_body, item.gen_init->lhs->text,
                                        scope));
        break;
      case ModuleItemKind::kGenerateCase:
        for (GenerateCaseItem& choice : item.gen_case_items)
          GenerateBlock(choice.body, scope);
        break;
      case ModuleItemKind::kFunctionDecl:
      case ModuleItemKind::kTaskDecl:
        Statements(item.func_body_stmts, scope, &item.func_body_stmts);
        break;
      case ModuleItemKind::kClassDecl:
        Class(*item.class_decl);
        break;
      case ModuleItemKind::kNestedModuleDecl:
        Module(*item.nested_module_decl);
        break;
      default:
        if (item.body != nullptr) NestedStatement(item.body, scope);
        break;
    }
  }

  void GenerateBlock(std::vector<ModuleItem*>& items, const NameScope& outer) {
    Items(items, scopes_.OpenGenerateBlock(items, {}, outer));
  }

  void Statements(const std::vector<Stmt*>& stmts, const NameScope& outer,
                  std::vector<Stmt*>* list) {
    std::vector<Stmt*> written;
    std::ranges::copy_if(stmts, std::back_inserter(written),
                         [](const Stmt* stmt) { return stmt != nullptr; });
    NameScope& locals = scopes_.OpenLocals(outer);
    scopes_.DeclareStmts(written, locals);
    const NameScope& scope = scopes_.KeepLocals(locals);
    if (&scope != &outer) lists_[&scope].stmts = list;
    for (Stmt* stmt : written) Gather(stmt->decl_item, scope);
    for (Stmt* stmt : written) NestedStatement(stmt, scope);
  }

  void NestedStatement(Stmt* stmt, const NameScope& scope) {
    if (stmt == nullptr) return;
    if (stmt->kind == StmtKind::kBlock || stmt->kind == StmtKind::kFork) {
      std::vector<Stmt*> children;
      ForEachChildStmt(stmt,
                       [&children](Stmt* sub) { children.push_back(sub); });
      Statements(
          children, scope,
          stmt->kind == StmtKind::kBlock ? &stmt->stmts : &stmt->fork_stmts);
      return;
    }
    ForEachChildStmt(
        stmt, [this, &scope](Stmt* sub) { NestedStatement(sub, scope); });
  }

  void Class(ClassDecl& cls) {
    const NameScope& scope = scopes_.ClassScope(cls);
    classes_.push_back(&cls);
    definitions_.AddClass(cls.name, *scope.outer);
    TypeParameters(cls, scope);
    lists_[&scope].class_members = &cls.members;
    for (ClassMember* member : cls.members) Gather(member->typedef_item, scope);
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

  const CompilationUnit& unit_;
  ValueScopes scopes_;
  ScopeNames names_;
  TypeDefinitions definitions_;
  DeclaringLists lists_;
  std::vector<ClassDecl*> classes_;
  DiagEngine& diag_;
};

}  // namespace

using DeclaredInUnits = std::vector<std::unique_ptr<DeclaredTypes>>;

static DeclaredInUnits TypesDeclaredIn(
    const std::vector<CompilationUnit*>& units, DiagEngine& diag) {
  DeclaredInUnits declared;
  declared.reserve(units.size());
  for (CompilationUnit* unit : units)
    declared.push_back(std::make_unique<DeclaredTypes>(*unit, diag));
  return declared;
}

static bool NameOwnTypesIn(const DeclaredInUnits& declared, Arena& arena) {
  ScopeCounts declaring;
  for (const auto& types : declared) types->CountScopes(declaring);
  NameSet class_names;
  for (const auto& types : declared)
    types->AddClassNames(declaring, class_names);
  OwnTypeNames names(arena);
  for (const auto& types : declared)
    types->GiveOwnNames(declaring, class_names, names);
  if (!names.AnyGiven()) return false;
  for (const auto& types : declared) types->NameUsesOfOwn(names);
  for (const auto& types : declared) types->NameOwn(names);
  return true;
}

void SettleTypedefNames(const std::vector<CompilationUnit*>& units,
                        Arena& arena, DiagEngine& diag) {
  DeclaredInUnits declared = TypesDeclaredIn(units, diag);
  if (NameOwnTypesIn(declared, arena)) declared = TypesDeclaredIn(units, diag);
  for (std::size_t i = 0; i < units.size(); ++i) {
    declared[i]->BreakCycles();
    if (declared[i]->NameHidden(arena)) {
      DeclaredTypes(*units[i], diag).WriteOutInterfaces(arena);
    } else {
      declared[i]->WriteOutInterfaces(arena);
    }
  }
}

}  // namespace delta
