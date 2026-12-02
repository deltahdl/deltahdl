#include <format>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/elaborator.h"
#include "elaborator/subroutine_names.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

bool DeclaresFunction(const ClassDecl* cls, std::string_view name) {
  for (const ClassMember* member : cls->members) {
    if (member->kind == ClassMemberKind::kMethod &&
        member->method->kind == ModuleItemKind::kFunctionDecl &&
        member->name == name) {
      return true;
    }
  }
  return false;
}

// A class property shares the class's scope with its methods, so one named
// like a function of the class is another object of the function's name.
void ReportPropertiesNamedLikeAFunction(const ClassDecl* cls,
                                        DiagEngine& diag) {
  for (const ClassMember* member : cls->members) {
    if (member->kind != ClassMemberKind::kProperty || member->name.empty() ||
        !DeclaresFunction(cls, member->name)) {
      continue;
    }
    diag.Error(member->loc,
               std::format("declaration of '{}' conflicts with function name",
                           member->name),
               Subclause("13.4.1"));
  }
}

// Checks the functions of a class and of every class nested in it, each
// seeing the members of the classes enclosing it.
void CheckClassFunctions(const ClassDecl* cls, SubroutineNameScope where,
                         DiagEngine& diag) {
  where.classes.insert(where.classes.begin(), cls);
  for (const ClassMember* member : cls->members) {
    if (member->kind == ClassMemberKind::kMethod &&
        member->method->kind == ModuleItemKind::kFunctionDecl) {
      CheckFunctionStatements(member->method, where, diag);
    }
    if (member->nested_class != nullptr) {
      CheckClassFunctions(member->nested_class, where, diag);
    }
  }
  ReportPropertiesNamedLikeAFunction(cls, diag);
}

void CheckFunctionsAmong(const std::vector<ModuleItem*>& items,
                         const SubroutineNameScope& where, DiagEngine& diag) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kFunctionDecl) {
      CheckFunctionStatements(item, where, diag);
    }
    if (item->kind == ModuleItemKind::kClassDecl) {
      CheckClassFunctions(item->class_decl, where, diag);
    }
  }
}

}  // namespace

SubroutineNameScope Elaborator::ModuleSubroutineNameScope() const {
  SubroutineNameScope where{.unit = unit_};
  for (auto it = gen_body_owners_.rbegin(); it != gen_body_owners_.rend();
       ++it) {
    where.items.push_back(static_cast<const std::vector<ModuleItem*>*>(*it));
  }
  if (!module_decl_path_.empty() && module_decl_path_.back() != nullptr) {
    where.items.push_back(&module_decl_path_.back()->items);
    where.ports = &module_decl_path_.back()->ports;
  }
  return where;
}

void Elaborator::ValidateClassMethods(const ClassDecl* cls,
                                      SubroutineNameScope where) {
  where.classes.insert(where.classes.begin(), cls);
  for (const ClassMember* member : cls->members) {
    if (member->kind == ClassMemberKind::kMethod) {
      ValidateFunctionBody(member->method, where, true);
    }
    if (member->nested_class != nullptr) {
      CheckClassFunctions(member->nested_class, where, diag_);
    }
  }
  ReportPropertiesNamedLikeAFunction(cls, diag_);
}

void Elaborator::ValidateClassMethodBodies(const ModuleDecl* decl) {
  const SubroutineNameScope kInUnit{.unit = unit_, .items = {&unit_->cu_items}};
  for (const ClassDecl* cls : unit_->classes)
    ValidateClassMethods(cls, kInUnit);
  const SubroutineNameScope kInModule{
      .unit = unit_, .items = {&decl->items}, .ports = &decl->ports};
  for (const ModuleItem* item : decl->items) {
    if (item->kind == ModuleItemKind::kClassDecl) {
      ValidateClassMethods(item->class_decl, kInModule);
    }
  }
}

// The functions no design element holds are walked once for the design: those
// of each package, with its classes' methods, and those of the compilation
// unit. The unit's classes are walked with each module's own classes.
void Elaborator::ValidateUnitAndPackageFunctionBodies() {
  for (const PackageDecl* pkg : unit_->packages) {
    CheckFunctionsAmong(
        pkg->items, {.unit = unit_, .items = {&pkg->items}, .sees_unit = false},
        diag_);
  }
  const SubroutineNameScope kInUnit{.unit = unit_, .items = {&unit_->cu_items}};
  for (const ModuleItem* item : unit_->cu_items) {
    if (item->kind == ModuleItemKind::kFunctionDecl) {
      CheckFunctionStatements(item, kInUnit, diag_);
    }
  }
}

}  // namespace delta
