#include <format>
#include <string_view>
#include <unordered_map>

#include "common/diagnostic.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_modport_imports.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using VifTypeMap = std::unordered_map<std::string_view, std::string_view>;
using VifModportMap = std::unordered_map<std::string_view, std::string_view>;

struct VifScope {
  VifTypeMap types;
  VifModportMap modports;
  VifTypeMap interfaces;
};

const DataType* VirtualInterfaceOf(const DataType& type,
                                   const TypedefMap& typedefs) {
  const DataType* end = TypeAtChainEnd(type, typedefs);
  return end != nullptr && end->kind == DataTypeKind::kVirtualInterface
             ? end
             : nullptr;
}

void DeclareLocal(std::string_view name, const DataType& type,
                  const TypedefMap& typedefs, VifScope& scope) {
  scope.types.erase(name);
  scope.modports.erase(name);
  scope.interfaces.erase(name);
  const DataType* vif = VirtualInterfaceOf(type, typedefs);
  if (vif == nullptr) return;
  scope.types[name] = vif->type_name;
  scope.modports[name] = vif->modport_name;
}

VifScope WithinSubroutine(const ModuleItem& item, VifScope scope,
                          const TypedefMap& typedefs) {
  for (const FunctionArg& formal : item.func_args)
    DeclareLocal(formal.name, formal.data_type, typedefs, scope);
  for (const Stmt* s : item.func_body_stmts) {
    if (s->kind == StmtKind::kVarDecl)
      DeclareLocal(s->var_name, s->var_decl_type, typedefs, scope);
  }
  return scope;
}

const ModuleDecl* FindInterfaceDeclByName(const CompilationUnit* unit,
                                          std::string_view name) {
  for (const auto* i : unit->interfaces) {
    if (i->name == name && !i->is_extern) return i;
  }
  return nullptr;
}

const ModportDecl* FindModport(const ModuleDecl* iface,
                               std::string_view modport_name) {
  if (!iface || modport_name.empty()) return nullptr;
  for (const auto* mp : iface->modports) {
    if (mp->name == modport_name) return mp;
  }
  return nullptr;
}

bool GenerateConstructNamesBlock(const ModuleItem* it, std::string_view name) {
  if (it == nullptr) return false;
  if (!it->name_is_generated && it->name == name) return true;
  for (const auto& case_item : it->gen_case_items) {
    if (!case_item.name_is_generated && case_item.label == name) return true;
  }
  return it->kind == ModuleItemKind::kGenerateIf &&
         GenerateConstructNamesBlock(it->gen_else, name);
}

const ModuleItem* FindVifClockingBlockItem(const ModuleDecl* iface,
                                           std::string_view block_name,
                                           bool& member_exists) {
  member_exists = false;
  for (const auto* it : iface->items) {
    if (it->kind == ModuleItemKind::kClockingBlock && it->name == block_name) {
      return it;
    }
    if ((it->kind == ModuleItemKind::kVarDecl ||
         it->kind == ModuleItemKind::kNetDecl) &&
        it->name == block_name) {
      member_exists = true;
    }
    if (it->kind == ModuleItemKind::kModuleInst && it->inst_name == block_name)
      member_exists = true;
    if ((it->kind == ModuleItemKind::kGenerateIf ||
         it->kind == ModuleItemKind::kGenerateFor ||
         it->kind == ModuleItemKind::kGenerateCase) &&
        GenerateConstructNamesBlock(it, block_name)) {
      member_exists = true;
    }
  }
  return nullptr;
}

bool ModportExposesClockingBlock(const ModportDecl* modport,
                                 std::string_view block_name) {
  for (const auto& p : modport->ports) {
    if (p.is_clocking && p.name == block_name) return true;
  }
  return false;
}

bool ClockingBlockHasSignal(const ModuleItem* cb_item,
                            std::string_view sig_name) {
  for (const auto& sig : cb_item->clocking_signals) {
    if (sig.name == sig_name) return true;
  }
  return false;
}

void CheckResolvedVifClockingAccess(const Expr* e,
                                    const VifTypeMap::const_iterator& vif_it,
                                    const VifModportMap& vif_mps,
                                    const CompilationUnit* unit,
                                    DiagEngine& diag) {
  std::string_view block_name = e->lhs->rhs->text;
  std::string_view sig_name = e->rhs->text;
  const auto* iface = FindInterfaceDeclByName(unit, vif_it->second);
  if (!iface) return;

  const std::string_view kModportName = vif_mps.at(e->lhs->lhs->text);
  const ModportDecl* modport = FindModport(iface, kModportName);

  bool member_exists = false;
  const ModuleItem* cb_item =
      FindVifClockingBlockItem(iface, block_name, member_exists);

  if (cb_item && modport && !ModportExposesClockingBlock(modport, block_name)) {
    diag.Error(
        e->range.start,
        std::format("clocking block '{}' is not accessible through modport "
                    "'{}' of interface '{}'",
                    block_name, kModportName, vif_it->second),
        Subclause("25.5.5"));
    return;
  }

  if (!cb_item && !member_exists) {
    diag.Error(e->range.start,
               std::format("'{}' is not a clocking block or member of "
                           "interface '{}'",
                           block_name, vif_it->second),
               Subclause("25.9"));
  } else if (cb_item && !sig_name.empty() &&
             !ClockingBlockHasSignal(cb_item, sig_name)) {
    diag.Error(e->range.start,
               std::format("'{}' is not a signal of clocking block '{}' in "
                           "interface '{}'",
                           sig_name, block_name, vif_it->second),
               Subclause("25.9.1"));
  }
}

void CheckVifClockingExpr(const Expr* e, const VifTypeMap& vifs,
                          const VifModportMap& vif_mps,
                          const CompilationUnit* unit, DiagEngine& diag) {
  if (!e) return;
  if (e->kind == ExprKind::kMemberAccess &&
      e->lhs->kind == ExprKind::kMemberAccess &&
      e->lhs->lhs->kind == ExprKind::kIdentifier) {
    auto vif_it = vifs.find(e->lhs->lhs->text);
    if (vif_it != vifs.end()) {
      CheckResolvedVifClockingAccess(e, vif_it, vif_mps, unit, diag);
    }
  }
  CheckVifClockingExpr(e->lhs, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(e->rhs, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(e->base, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(e->index, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(e->condition, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(e->true_expr, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(e->false_expr, vifs, vif_mps, unit, diag);
  for (const auto* elem : e->elements) {
    CheckVifClockingExpr(elem, vifs, vif_mps, unit, diag);
  }
  for (const auto* arg : e->args) {
    CheckVifClockingExpr(arg, vifs, vif_mps, unit, diag);
  }
}

void WalkStmtsForVifClocking(const Stmt* s, const VifTypeMap& vifs,
                             const VifModportMap& vif_mps,
                             const CompilationUnit* unit, DiagEngine& diag) {
  if (!s) return;
  CheckVifClockingExpr(s->lhs, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(s->rhs, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(s->expr, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(s->condition, vifs, vif_mps, unit, diag);
  CheckVifClockingExpr(s->var_init, vifs, vif_mps, unit, diag);
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    WalkStmtsForVifClocking(sub, vifs, vif_mps, unit, diag);
  });
}

void CheckArrayOfVifInitElement(const Expr* elem, std::string_view iface_type,
                                const VifScope& scope, DiagEngine& diag) {
  if (elem->kind != ExprKind::kIdentifier) return;
  auto inst_it = scope.interfaces.find(elem->text);
  if (inst_it != scope.interfaces.end()) {
    if (inst_it->second != iface_type) {
      diag.Error(
          elem->range.start,
          std::format("interface instance '{}' of type '{}' is not compatible "
                      "with virtual interface element type '{}'",
                      elem->text, inst_it->second, iface_type),
          Subclause("25.9"));
    }
    return;
  }
  auto vif_it = scope.types.find(elem->text);
  if (vif_it != scope.types.end()) {
    if (vif_it->second != iface_type) {
      diag.Error(
          elem->range.start,
          std::format("virtual interface '{}' of type '{}' is not compatible "
                      "with element type '{}'",
                      elem->text, vif_it->second, iface_type),
          Subclause("25.9"));
    }
  }
}

void CheckArraysOfVifInit(const Stmt* s, const VifScope& scope,
                          const TypedefMap& typedefs, DiagEngine& diag) {
  if (!s) return;
  const DataType* vif = s->kind == StmtKind::kVarDecl
                            ? VirtualInterfaceOf(s->var_decl_type, typedefs)
                            : nullptr;
  if (vif != nullptr && s->var_init != nullptr &&
      s->var_init->kind == ExprKind::kAssignmentPattern) {
    for (const auto* elem : s->var_init->elements)
      CheckArrayOfVifInitElement(elem, vif->type_name, scope, diag);
  }
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    CheckArraysOfVifInit(sub, scope, typedefs, diag);
  });
}

}  // namespace

void Elaborator::ValidateVirtualInterfaceClocking(const ModuleDecl* decl) {
  const VifScope kModule{vi_var_interface_types_, vi_var_modports_,
                         interface_inst_types_};
  const auto kCheck = [this](const Stmt* s, const VifScope& scope) {
    WalkStmtsForVifClocking(s, scope.types, scope.modports, unit_, diag_);
    CheckArraysOfVifInit(s, scope, typedefs_, diag_);
  };
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kTaskDecl ||
        item->kind == ModuleItemKind::kFunctionDecl) {
      const VifScope kScope = WithinSubroutine(*item, kModule, typedefs_);
      for (const Stmt* s : item->func_body_stmts) kCheck(s, kScope);
    } else if (IsProceduralItemKind(item->kind)) {
      kCheck(item->body, kModule);
    }
  }
}

namespace {

using IfacePortTypeMap = std::unordered_map<std::string_view, std::string_view>;
using IfacePortModportMap =
    std::unordered_map<std::string_view, std::string_view>;

struct IfaceAccessContext {
  const IfacePortTypeMap& iface_ports;
  const IfacePortModportMap& port_mps;
  const VifTypeMap& vifs;
  const VifModportMap& vif_mps;
  const CompilationUnit* unit;
  DiagEngine& diag;
};

bool IsListableInModport(ModuleItemKind kind) {
  switch (kind) {
    case ModuleItemKind::kNetDecl:
    case ModuleItemKind::kVarDecl:
    case ModuleItemKind::kTaskDecl:
    case ModuleItemKind::kFunctionDecl:
    case ModuleItemKind::kClockingBlock:
      return true;
    default:
      return false;
  }
}

const ModuleItem* FindInterfaceItemByName(const ModuleDecl* iface,
                                          std::string_view name) {
  for (const auto* it : iface->items) {
    if (it->name == name) return it;
  }
  return nullptr;
}

bool ModportListsMember(const ModportDecl* mp, std::string_view name) {
  for (const auto& p : mp->ports) {
    if (p.name == name) return true;
  }
  return false;
}

struct ModportReach {
  std::string_view iface_type;
  std::string_view modport_name;
  const ModuleDecl* iface = nullptr;
  const ModportDecl* mp = nullptr;
  bool through_port = false;
};

bool ReachModport(std::string_view base_name, const IfaceAccessContext& ctx,
                  ModportReach& reach) {
  auto pit = ctx.iface_ports.find(base_name);
  if (pit != ctx.iface_ports.end()) {
    reach.iface_type = pit->second;
    reach.modport_name = ctx.port_mps.at(base_name);
    reach.through_port = true;
  } else {
    auto vit = ctx.vifs.find(base_name);
    if (vit != ctx.vifs.end()) {
      reach.iface_type = vit->second;
      reach.modport_name = ctx.vif_mps.at(base_name);
    }
  }
  if (reach.modport_name.empty()) return false;
  reach.iface = FindInterfaceDeclByName(ctx.unit, reach.iface_type);
  reach.mp = FindModport(reach.iface, reach.modport_name);
  return reach.mp != nullptr;
}

void CheckInterfaceObjectMemberAccess(const Expr* e,
                                      const IfaceAccessContext& ctx) {
  auto member_name = e->rhs->text;
  ModportReach reach;
  if (!ReachModport(e->lhs->text, ctx, reach)) return;
  const auto* member = FindInterfaceItemByName(reach.iface, member_name);
  if (member == nullptr || !IsListableInModport(member->kind) ||
      ModportListsMember(reach.mp, member_name)) {
    return;
  }
  if (member->kind == ModuleItemKind::kClockingBlock) {
    if (!reach.through_port) return;
    ctx.diag.Error(
        e->range.start,
        std::format("clocking block '{}' is not accessible through modport "
                    "'{}' of interface '{}'",
                    member_name, reach.modport_name, reach.iface_type),
        Subclause("25.5.5"));
  } else {
    ctx.diag.Error(
        e->range.start,
        std::format(
            "'{}' is not accessible through modport '{}' of interface '{}'",
            member_name, reach.modport_name, reach.iface_type),
        Subclause("25.5"));
  }
}

bool DeclaresVariable(const ModuleDecl* iface, std::string_view name) {
  for (const auto* it : iface->items) {
    if (it->kind == ModuleItemKind::kVarDecl && it->name == name) return true;
  }
  return false;
}

void CheckModportInputTarget(const Expr* target,
                             const IfaceAccessContext& ctx) {
  while (target->kind == ExprKind::kSelect) target = target->base;
  if (target->kind != ExprKind::kMemberAccess) return;
  std::string_view member = target->rhs->text;
  ModportReach reach;
  if (!ReachModport(target->lhs->text, ctx, reach) ||
      !DeclaresVariable(reach.iface, member)) {
    return;
  }
  for (const auto& port : reach.mp->ports) {
    if (port.name == member && port.direction == Direction::kInput) {
      ctx.diag.Error(target->range.start,
                     std::format("'{}' is an input of modport '{}' of "
                                 "interface '{}' and cannot be the target of "
                                 "an assignment",
                                 member, reach.modport_name, reach.iface_type),
                     Subclause("25.5"));
    }
  }
}

void CheckInterfaceObjectAccessExpr(const Expr* e,
                                    const IfaceAccessContext& ctx) {
  if (!e) return;
  if (e->kind == ExprKind::kMemberAccess &&
      e->lhs->kind == ExprKind::kIdentifier) {
    CheckInterfaceObjectMemberAccess(e, ctx);
  }
  CheckInterfaceObjectAccessExpr(e->lhs, ctx);
  CheckInterfaceObjectAccessExpr(e->rhs, ctx);
  CheckInterfaceObjectAccessExpr(e->base, ctx);
  CheckInterfaceObjectAccessExpr(e->index, ctx);
  CheckInterfaceObjectAccessExpr(e->condition, ctx);
  CheckInterfaceObjectAccessExpr(e->true_expr, ctx);
  CheckInterfaceObjectAccessExpr(e->false_expr, ctx);
  for (const auto* elem : e->elements) {
    CheckInterfaceObjectAccessExpr(elem, ctx);
  }
  for (const auto* arg : e->args) {
    CheckInterfaceObjectAccessExpr(arg, ctx);
  }
}

void CheckInterfaceObjectAccessStmtExprs(const Stmt* s,
                                         const IfaceAccessContext& ctx) {
  if (s->kind == StmtKind::kBlockingAssign ||
      s->kind == StmtKind::kNonblockingAssign) {
    CheckModportInputTarget(s->lhs, ctx);
  }
  CheckInterfaceObjectAccessExpr(s->lhs, ctx);
  CheckInterfaceObjectAccessExpr(s->rhs, ctx);
  CheckInterfaceObjectAccessExpr(s->expr, ctx);
  CheckInterfaceObjectAccessExpr(s->condition, ctx);
  CheckInterfaceObjectAccessExpr(s->var_init, ctx);
}

void WalkStmtsForInterfaceObjectAccess(const Stmt* s,
                                       const IfaceAccessContext& ctx) {
  if (!s) return;
  CheckInterfaceObjectAccessStmtExprs(s, ctx);
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    WalkStmtsForInterfaceObjectAccess(sub, ctx);
  });
}

void CheckInterfaceObjectAccessSubroutine(const ModuleItem& item,
                                          const IfaceAccessContext& outer,
                                          const TypedefMap& typedefs) {
  const VifScope kScope = WithinSubroutine(
      item, {outer.vifs, outer.vif_mps, outer.iface_ports}, typedefs);
  const IfaceAccessContext kCtx{kScope.interfaces, outer.port_mps, kScope.types,
                                kScope.modports,   outer.unit,     outer.diag};
  for (const Stmt* s : item.func_body_stmts)
    WalkStmtsForInterfaceObjectAccess(s, kCtx);
}

void CheckInterfaceObjectAccessItem(const ModuleItem* item,
                                    const IfaceAccessContext& module_ctx,
                                    const TypedefMap& typedefs) {
  if (item->kind == ModuleItemKind::kTaskDecl ||
      item->kind == ModuleItemKind::kFunctionDecl) {
    CheckInterfaceObjectAccessSubroutine(*item, module_ctx, typedefs);
  } else if (item->kind == ModuleItemKind::kContAssign) {
    CheckModportInputTarget(item->assign_lhs, module_ctx);
    CheckInterfaceObjectAccessExpr(item->assign_lhs, module_ctx);
    CheckInterfaceObjectAccessExpr(item->assign_rhs, module_ctx);
  } else if (IsProceduralItemKind(item->kind)) {
    WalkStmtsForInterfaceObjectAccess(item->body, module_ctx);
  }
}

bool IsUnscopedName(const DataType& type) {
  return type.kind == DataTypeKind::kNamed && type.scope_name.empty();
}

}  // namespace

const ModuleDecl* Elaborator::InterfaceNamed(std::string_view name) const {
  const ModuleDecl* found = FindModuleInScope(name);
  if (found != nullptr && found->decl_kind == ModuleDeclKind::kInterface) {
    return found;
  }
  return FindInterfaceDeclByName(unit_, name);
}

const ModuleDecl* Elaborator::InterfaceOfPort(const PortDecl& port) const {
  if (port.direction != Direction::kNone || !IsUnscopedName(port.data_type)) {
    return nullptr;
  }
  return InterfaceNamed(port.data_type.type_name);
}

void Elaborator::ReportDirectionsOfInterfacePorts(const ModuleDecl& decl) {
  if (decl.decl_kind == ModuleDeclKind::kChecker) return;
  for (const PortDecl& port : decl.ports) {
    const DataType& type = port.data_type;
    if (port.direction == Direction::kNone || !IsUnscopedName(type) ||
        NamesVisibleType(type.type_name) ||
        InterfaceNamed(type.type_name) == nullptr) {
      continue;
    }
    diag_.ErrorOnce(
        port.loc,
        std::format("interface port '{}' is declared with a direction, which "
                    "an interface port's header does not take",
                    port.name),
        Subclause("23.2.2.2"));
  }
}

void Elaborator::ValidateInterfaceObjectAccess(const ModuleDecl* decl) {
  IfacePortTypeMap iface_ports;
  IfacePortModportMap port_mps;
  SelectedModports selected;
  for (const auto& port : decl->ports) {
    const ModuleDecl* ifc = InterfaceOfPort(port);
    if (ifc == nullptr) continue;
    iface_ports[port.name] = port.data_type.type_name;
    port_mps[port.name] = port.data_type.modport_name;
    if (const auto* mp = FindModport(ifc, port.data_type.modport_name))
      selected[port.name] = {ifc, mp};
  }
  CheckModportImportCalls(decl, selected, diag_);

  const IfaceAccessContext kModuleCtx{
      iface_ports,      port_mps, vi_var_interface_types_,
      vi_var_modports_, unit_,    diag_};
  for (const auto* item : decl->items) {
    CheckInterfaceObjectAccessItem(item, kModuleCtx, typedefs_);
  }
}

static bool GenericPortActual(
    const PortDecl& port, const Expr* conn,
    const std::unordered_map<std::string_view, std::string_view>& instances,
    std::string_view& iface_type, std::string_view& modport) {
  auto it = instances.find(ConnectedInterfaceName(conn));
  if (it == instances.end()) return false;
  iface_type = it->second;
  modport = port.data_type.modport_name;
  if (modport.empty() && conn->kind == ExprKind::kMemberAccess) {
    modport = conn->rhs->text;
  }
  return !modport.empty();
}

void Elaborator::ValidateGenericPortModportAccess(const ModuleDecl* child,
                                                  const RtlirModuleInst& inst) {
  IfacePortTypeMap iface_ports;
  IfacePortModportMap port_mps;
  for (const auto& port : child->ports) {
    if (!port.is_interface_port || !port.data_type.type_name.empty()) continue;
    const Expr* conn = nullptr;
    for (const auto& binding : inst.port_bindings)
      if (binding.port_name == port.name) conn = binding.connection;
    std::string_view iface_type;
    std::string_view modport;
    if (!GenericPortActual(port, conn, interface_inst_types_, iface_type,
                           modport))
      continue;
    iface_ports[port.name] = iface_type;
    port_mps[port.name] = modport;
  }
  if (iface_ports.empty()) return;
  const VifTypeMap kNoVifs;
  const VifModportMap kNoVifModports;
  const IfaceAccessContext kCtx{iface_ports,    port_mps, kNoVifs,
                                kNoVifModports, unit_,    diag_};
  for (const auto* item : child->items) {
    CheckInterfaceObjectAccessItem(item, kCtx, typedefs_);
  }
}

void Elaborator::ValidateInterconnectContAssign(const ModuleItem* item) {
  if (ExprUsesInterconnect(item->assign_lhs, declared_interconnects_)) {
    diag_.Error(item->loc,
                "interconnect net cannot be used in continuous assignment",
                Subclause("6.6.8"));
  }

  if (ExprUsesInterconnect(item->assign_rhs, declared_interconnects_)) {
    diag_.Error(item->loc, "interconnect net cannot be used in expression",
                Subclause("6.6.8"));
  }
}

}  // namespace delta
