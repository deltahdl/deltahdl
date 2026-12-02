#include <cstddef>
#include <format>
#include <string_view>
#include <utility>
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

void ReportPropertiesNamedLikeAFunction(const ClassDecl* cls,
                                        DiagEngine& diag) {
  for (const ClassMember* member : cls->members) {
    if (member->kind != ClassMemberKind::kProperty ||
        !DeclaresFunction(cls, member->name)) {
      continue;
    }
    diag.Error(member->loc,
               std::format("declaration of '{}' conflicts with function name",
                           member->name),
               Subclause("13.4.1"));
  }
}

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
  const ModuleDecl* decl = module_decl_path_.back();
  where.items.push_back(&decl->items);
  where.ports = &decl->ports;
  where.instance_path = InstancePath();
  where.type_actuals = &typedefs_;
  return where;
}

std::vector<InstanceScope> Elaborator::InstancePath() const {
  std::vector<InstanceScope> path;
  for (std::size_t level = module_decl_path_.size(); level-- > 0;) {
    InstanceScope scope{.element = module_decl_path_[level]};
    if (level + 1 < module_decl_path_.size()) {
      const std::vector<const void*>& bodies = instantiating_bodies_[level + 1];
      for (auto it = bodies.rbegin(); it != bodies.rend(); ++it) {
        scope.scopes.push_back(
            static_cast<const std::vector<ModuleItem*>*>(*it));
      }
    }
    scope.scopes.push_back(&module_decl_path_[level]->items);
    path.push_back(std::move(scope));
  }
  return path;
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
  const SubroutineNameScope kInModule{.unit = unit_,
                                      .items = {&decl->items},
                                      .ports = &decl->ports,
                                      .instance_path = InstancePath(),
                                      .type_actuals = &typedefs_};
  for (const ModuleItem* item : decl->items) {
    if (item->kind == ModuleItemKind::kClassDecl) {
      ValidateClassMethods(item->class_decl, kInModule);
    }
  }
}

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
