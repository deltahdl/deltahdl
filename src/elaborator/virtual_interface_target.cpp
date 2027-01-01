#include "elaborator/virtual_interface_target.h"

#include <cstdint>
#include <format>
#include <functional>
#include <set>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/interface_body_references.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

void CollectInterfaceHeaderNames(const ModuleDecl* iface,
                                 std::unordered_set<std::string_view>& local) {
  for (const auto& p : iface->ports)
    if (!p.name.empty()) local.insert(p.name);
  for (const auto& param : iface->params) local.insert(param.first);
  for (const auto* mp : iface->modports) local.insert(mp->name);
}

void CollectInterfaceItemNames(const ModuleDecl* iface,
                               std::unordered_set<std::string_view>& local) {
  for (const auto* it : iface->items) {
    if (!it->name.empty()) local.insert(it->name);
    if (!it->inst_name.empty()) local.insert(it->inst_name);
  }
}

std::unordered_set<std::string_view> CollectInterfaceLocalNames(
    const ModuleDecl* iface) {
  std::unordered_set<std::string_view> local;
  CollectInterfaceHeaderNames(iface, local);
  CollectInterfaceItemNames(iface, local);
  return local;
}

bool InterfaceContainsExternalReference(const ModuleDecl* iface) {
  for (const auto& p : iface->ports) {
    if (p.is_interface_port) return true;
  }
  std::unordered_set<std::string_view> local =
      CollectInterfaceLocalNames(iface);
  for (const auto* it : iface->items) {
    if (ExprRefersOutsideInterface(it->init_expr, local)) return true;
    if (ExprRefersOutsideInterface(it->assign_lhs, local)) return true;
    if (ExprRefersOutsideInterface(it->assign_rhs, local)) return true;
  }
  return BodyRefersOutsideInterface(iface, local);
}

using EnclosingModules =
    std::unordered_map<const ModuleDecl*, const ModuleDecl*>;

void NoteModulesIn(const ModuleDecl& outer, EnclosingModules& enclosing) {
  for (const ModuleItem* item : outer.items) {
    if (item->kind != ModuleItemKind::kNestedModuleDecl) continue;
    enclosing.emplace(item->nested_module_decl, &outer);
    NoteModulesIn(*item->nested_module_decl, enclosing);
  }
}

const ModuleDecl* DeclaredAround(const ModuleDecl* within,
                                 std::string_view name,
                                 const EnclosingModules& enclosing) {
  while (within != nullptr) {
    for (const ModuleItem* item : within->items) {
      if (item->kind == ModuleItemKind::kNestedModuleDecl &&
          item->nested_module_decl->name == name)
        return item->nested_module_decl;
    }
    const auto kOuter = enclosing.find(within);
    within = kOuter == enclosing.end() ? nullptr : kOuter->second;
  }
  return nullptr;
}

}  // namespace

void ValidateVirtualInterfaceTarget(const DataType& type, SourceLoc loc,
                                    const ModuleDecl* iface_decl,
                                    DiagEngine& diag) {
  std::string_view iface_name = type.type_name;
  std::string_view modport_name = type.modport_name;
  if (!iface_decl || iface_decl->decl_kind != ModuleDeclKind::kInterface) {
    diag.Error(loc,
               std::format("unknown interface '{}' in virtual interface "
                           "declaration",
                           iface_name),
               Subclause("25.9"));
  } else if (!modport_name.empty()) {
    bool found = false;
    for (const auto* mp : iface_decl->modports) {
      if (mp->name == modport_name) {
        found = true;
        break;
      }
    }
    if (!found) {
      diag.Error(loc,
                 std::format("modport '{}' not found in interface '{}'",
                             modport_name, iface_name),
                 Subclause("25.9"));
    }
  }
  if (iface_decl && iface_decl->decl_kind == ModuleDeclKind::kInterface &&
      InterfaceContainsExternalReference(iface_decl)) {
    diag.Error(loc,
               std::format("interface '{}' contains references to objects "
                           "outside its body and cannot be used as a "
                           "virtual interface",
                           iface_name),
               Subclause("25.9"));
  }
}

void ValidateVirtualInterfaceUses(
    const CompilationUnit& unit,
    const std::function<const ModuleDecl*(std::string_view)>& find_module,
    DiagEngine& diag) {
  EnclosingModules enclosing;
  for (const auto* decls : {&unit.modules, &unit.interfaces, &unit.programs}) {
    for (const ModuleDecl* decl : *decls) NoteModulesIn(*decl, enclosing);
  }
  std::set<std::tuple<std::uint32_t, std::uint32_t, std::uint32_t>> judged;
  for (const auto& [kType, kLoc, kWithin] : unit.virtual_interface_uses) {
    if (!judged.emplace(kLoc.file_id, kLoc.line, kLoc.column).second) continue;
    const ModuleDecl* decl =
        DeclaredAround(kWithin, kType.type_name, enclosing);
    ValidateVirtualInterfaceTarget(
        kType, kLoc, decl == nullptr ? find_module(kType.type_name) : decl,
        diag);
  }
}

void ValidateVirtualInterfaceType(
    const DataType& type, SourceLoc loc,
    const std::function<const ModuleDecl*(std::string_view)>& find_module,
    DiagEngine& diag) {
  if (type.kind != DataTypeKind::kVirtualInterface) return;
  ValidateVirtualInterfaceTarget(type, loc, find_module(type.type_name), diag);
}

}  // namespace delta
