#include <algorithm>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/assertion_rules.h"
#include "elaborator/checker_actual_rules.h"
#include "elaborator/checker_instance_binding.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_node_attributes.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/implication_operator_rules.h"
#include "elaborator/interconnect_uses.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/net_data_type.h"
#include "elaborator/param_value_assignability.h"
#include "elaborator/procedural_checker_instance.h"
#include "elaborator/procedural_concurrent_assertion.h"
#include "elaborator/property_instance.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_alias.h"
#include "elaborator/rtlir_checker_site.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/specparam_values.h"
#include "elaborator/subroutine_instance_copy.h"
#include "elaborator/subroutine_names.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_param_scope_prefix.h"
#include "elaborator/type_ref_compare_fold.h"
#include "elaborator/type_ref_walks.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/uwire_drivers.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "parser/override_specifier_placement.h"

namespace delta {

void SetSpecparamStorage(RtlirVariable& var, const RtlirModule& mod) {
  const auto kSpecparam =
      std::ranges::find(mod.specparams, var.name, &RtlirParamDecl::name);
  const ParamStorageShape kShape = ParamStorageShapeOf(*kSpecparam);
  var.is_real = kSpecparam->is_real_value;
  var.is_signed = kShape.is_signed;
  var.width = var.is_real ? 64 : kShape.width;
  var.init_expr = kSpecparam->default_value;
  var.takes_value_range = !kSpecparam->has_decl_range;
}

void Elaborator::ElaborateSpecparam(ModuleItem* item, RtlirModule* mod) {
  RtlirVariable var;
  var.name = item->name;
  var.loc = item->loc;
  var.attrs = ResolveAttributes(item->attrs, diag_, BuildConstantScope(mod));
  SetSpecparamStorage(var, *mod);
  mod->variables.push_back(var);
  mod->specparam_names.push_back(var.name);
}

static std::string_view SelectedName(const RtlirPort& port) {
  const Expr* root = port.port_expr;
  while (root->kind == ExprKind::kSelect) root = root->base;
  return root->text;
}

bool PortSelectsFrom(const RtlirPort& port, std::string_view name) {
  return port.selected_width != 0 && SelectedName(port) == name;
}

std::optional<std::string_view> StoredSignal(std::string_view name,
                                             const RtlirModule& mod) {
  for (const auto& v : mod.variables) {
    if (v.name == name) return v.name;
  }
  for (const auto& n : mod.nets) {
    if (n.name == name) return n.name;
  }
  for (const auto& p : mod.ports) {
    if (p.Declares(name)) return p.name;
    if (PortSelectsFrom(p, name)) return SelectedName(p);
  }
  return std::nullopt;
}

bool IsNameDeclared(std::string_view name, const RtlirModule* mod) {
  return StoredSignal(name, *mod).has_value();
}

static bool IsParamDeclared(std::string_view name, const RtlirModule* mod,
                            const std::vector<std::string_view>& scopes) {
  for (const auto& p : mod->params) {
    if (p.name != name) continue;
    if (ParamVisibleFromScopes(p.gen_block_prefix, scopes)) return true;
  }
  return false;
}

bool Elaborator::MaybeCreateImplicitNet(std::string_view name, SourceLoc loc,
                                        RtlirModule* mod) {
  for (auto it = gen_prefix_scopes_.rbegin(); it != gen_prefix_scopes_.rend();
       ++it) {
    if (IsNameDeclared(std::string(*it) + std::string(name), mod)) return true;
  }
  if (IsNameDeclared(name, mod)) return true;
  if (IsParamDeclared(name, mod, gen_prefix_scopes_)) return true;
  if (UnitDeclaresData(unit_, name, loc)) return true;
  if (UnitDeclaresConstant(unit_, name, loc)) return true;
  if (ImportBringsInSignal(mod, unit_, name)) return true;
  return CreateImplicitNet(name, loc, mod);
}

bool Elaborator::CreateImplicitNet(std::string_view name, SourceLoc loc,
                                   RtlirModule* mod) {
  if (mod->default_nettype == NetType::kNone) {
    diag_.Error(loc,
                std::format("implicit net '{}' forbidden by "
                            "`default_nettype none",
                            name),
                Subclause("22.8"));
    return false;
  }
  std::string_view scoped = ScopedName(name);
  RtlirNet net = MakeImplicitPortNet(scoped, 1, false, mod->default_nettype);
  net.refers_outward = IsNameInEnclosingScope(name);
  net.implicit_ref_loc = loc;
  mod->nets.push_back(net);
  declared_names_.insert(scoped);
  net_names_.insert(name);
  if (net.net_type == NetType::kUwire) uwire_drivers_.Declare(scoped);
  return true;
}

void Elaborator::ValidateTypenameAsElabConstant(const Expr* init) {
  if (init->kind != ExprKind::kSystemCall) return;
  if (init->callee != "$typename") return;
  if (init->args.empty()) return;
  const auto* arg = init->args[0];
  if (arg->kind == ExprKind::kMemberAccess) {
    diag_.Error(arg->range.start,
                "$typename cannot serve as an elaboration-time constant when "
                "its argument is a hierarchical reference",
                Subclause("20.6.1"));
    return;
  }
  if (arg->kind != ExprKind::kSelect) return;
  auto it = var_array_info_.find(arg->base->text);
  if (it == var_array_info_.end()) return;
  if (!it->second.is_dynamic && !it->second.is_assoc) return;
  diag_.Error(arg->range.start,
              "$typename cannot serve as an elaboration-time constant when its "
              "argument selects an element of a dynamic object",
              Subclause("20.6.1"));
}

namespace {

void CheckGateInstanceArrayTerminalWidths(
    const ModuleItem* item, const RtlirModule* mod, const ScopeMap& scope,
    const std::unordered_set<std::string_view>& interconnect_names,
    DiagEngine& diag) {
  auto len = InstanceArrayLength(item, scope);
  if (!len) {
    diag.Error(item->loc,
               "gate, switch or primitive instance range bound is not a "
               "constant expression",
               Subclause("28.3.5"));
    return;
  }
  uint32_t array_len = *len;
  for (auto* term : item->gate_terminals) {
    uint32_t w = GateTerminalWidth(term, mod, scope);
    if (w == 0) continue;
    bool is_interconnect = term->kind == ExprKind::kIdentifier &&
                           interconnect_names.count(term->text) != 0;
    if (is_interconnect) {
      if (w != array_len) {
        diag.Error(item->loc,
                   "interconnect terminal of a gate or primitive instance "
                   "array must have a bit-length equal to the instance-array "
                   "length",
                   Subclause("28.3.6"));
        break;
      }
      continue;
    }
    if (w != 1 && w != array_len) {
      diag.Error(item->loc,
                 "gate or primitive array terminal width does not match "
                 "either the per-instance port width or the instance-array "
                 "length",
                 Subclause("28.3.6"));
      break;
    }
  }
}

void CheckGateInstNameDiagnostics(const ModuleItem* item, DiagEngine& diag) {
  if (!item->gate_inst_name.empty() &&
      item->gate_terminals[0]->kind == ExprKind::kIdentifier &&
      item->gate_terminals[0]->text == item->gate_inst_name) {
    diag.Error(item->loc,
               std::format("gate instance name '{}' conflicts with its "
                           "output net",
                           item->gate_inst_name),
               Subclause("23.9"));
  }
}

void RecordImportDecl(const ModuleItem* item, RtlirModule* mod) {
  if (item->import_item.is_header) return;
  RtlirImport imp;
  imp.package_name = item->import_item.package_name;
  imp.item_name = item->import_item.item_name;
  imp.is_wildcard = item->import_item.is_wildcard;
  mod->imports.push_back(imp);
}

void RecordClassDecl(
    const ModuleItem* item, RtlirModule* mod,
    std::unordered_set<std::string_view>& class_names,
    std::unordered_set<std::string_view>& parameterized_class_names) {
  class_names.insert(item->class_decl->name);
  if (!item->class_decl->params.empty()) {
    parameterized_class_names.insert(item->class_decl->name);
  }
  mod->class_decls.push_back(item->class_decl);
}

template <typename MakeNet>
void CreateImplicitNetsForTerminals(const std::vector<Expr*>& terminals,
                                    SourceLoc loc, MakeNet&& make_net) {
  for (auto* term : terminals) {
    if (term && term->kind == ExprKind::kIdentifier) {
      make_net(term->text, loc);
    }
  }
}

bool HasInstanceArrayRange(const ModuleItem* item) {
  return item->inst_range_left != nullptr && item->inst_range_right != nullptr;
}

std::string_view ModuleNameSpaceEntry(const ModuleItem* item) {
  switch (item->kind) {
    case ModuleItemKind::kParamDecl:
    case ModuleItemKind::kClassDecl:
    case ModuleItemKind::kLetDecl:
    case ModuleItemKind::kCovergroupDecl:
    case ModuleItemKind::kSequenceDecl:
    case ModuleItemKind::kPropertyDecl:
    case ModuleItemKind::kSpecparam:
      return item->name;
    case ModuleItemKind::kTypedef:
      return item->typedef_type.kind == DataTypeKind::kImplicit &&
                     item->typedef_type.type_ref_expr == nullptr
                 ? std::string_view{}
                 : item->name;
    case ModuleItemKind::kVarDecl:
      return item->is_genvar ? item->name : std::string_view{};
    case ModuleItemKind::kClockingBlock:
      return item->clocking_event.empty() ? std::string_view{} : item->name;
    case ModuleItemKind::kNestedModuleDecl:
      return item->nested_module_decl->is_extern
                 ? std::string_view{}
                 : item->nested_module_decl->name;
    default:
      return {};
  }
}

}  // namespace

void Elaborator::CheckPrimitiveTerminals(const ModuleItem* item,
                                         RtlirModule* mod) {
  const ScopeMap kScope = BuildConstantScope(mod);
  if (HasInstanceArrayRange(item)) {
    CheckGateInstanceArrayTerminalWidths(item, mod, kScope, interconnect_names_,
                                         diag_);
  }
  ValidatePrimitiveOutputTerminalWidths(
      item, mod, kScope,
      ScopedDeclarations{gen_prefix_scopes_, declared_names_}, diag_);
  ValidatePrimitiveDrivenTerminals(item, mod, kScope, gen_prefix_scopes_,
                                   diag_);
  ReportInterconnectInInstance(*item, declared_interconnects_, diag_);
  RecordUwirePrimitiveOutputs(uwire_drivers_, item,
                              {mod,
                               var_types_,
                               unit_,
                               unit_uwire_drivers_,
                               shared_unresolved_nets_,
                               {gen_prefix_scopes_, declared_names_},
                               kScope,
                               NamingIn(*mod)},
                              diag_);
}

static TypeRefCompareFolder RecordingInto(
    RtlirModule* mod, std::string_view gen_prefix,
    std::function<std::optional<int64_t>(const Expr*)> judge) {
  return [mod, gen_prefix, judge = std::move(judge)](const Expr* e,
                                                     const Expr* recorded_as) {
    std::optional<int64_t> holds = judge(e);
    if (holds.has_value()) {
      mod->type_ref_compares.push_back({.expr = recorded_as,
                                        .gen_prefix = gen_prefix,
                                        .holds = *holds != 0});
    }
    return holds;
  };
}

void Elaborator::ElaborateItem(ModuleItem* item, RtlirModule* mod) {
  if (item->kind == ModuleItemKind::kBindDirective) {
    generate_binds_.insert(item->bind_directive);
    return;
  }
  if (ItemCarriesDelay(item)) {
    ValidateItemDelaysNonNegative(item, BuildParamScope(mod), diag_);
  }
  DeclareInModuleNameSpace(ModuleNameSpaceEntry(item), item->loc);
  RecordNodeAttributes(*item, *mod, diag_,
                       [&] { return BuildConstantScope(mod); });
  ReportItemImplicationOperators(*item, diag_);
  const TypeRefCompareFolder kFold = RecordingInto(
      mod, InternedGenPrefix(),
      [this, mod](const Expr* e) { return EvalConstTypeRefCompare(e, mod); });
  type_ref_mod_ = mod;
  WalkItemExprsForTypeRefArg(item);
  FoldItemTypeRefCompares(item, kFold);
  auto report_type_params = [&] {
    ReportItemTypeParamErrors(*item,
                              {mod->params, typedefs_, class_names_, unit_},
                              {typedefs_, unit_, class_names_}, diag_);
  };
  report_type_params();
  const TypeRefResolver kAmongLocals =
      ResolverAmongLocals(mod, [this, mod](DataType& dt, SourceLoc loc) {
        ResolveTypeRef(dt, loc, mod);
      });
  ResolveItemPrefixTypeRefs(*item, kAmongLocals, arena_);
  EmitStatementEnumMembers(item, mod);
  if (ElaborateDeclItem(item, mod)) return;
  ResolveProceduralTypeRefs(
      item, kAmongLocals, arena_,
      [&](Stmt* s, std::span<const ProceduralLocal> locals) {
        InLocals(locals, [&] {
          CheckDynamicElementArgsOfStmt(s, mod);
          FoldTypeRefComparesOfStmt(s, kFold);
        });
        CarryLocalOperandDims(s, mod);
      });
  report_type_params();
  auto elaborate_let = [&](ModuleItem* let) { ElaborateLetFormals(let, mod); };
  ForEachBlockLet(item->body, elaborate_let);
  for (const Stmt* s : item->func_body_stmts) ForEachBlockLet(s, elaborate_let);
  ElaborateBehavioralItem(item, mod);
}

void Elaborator::ElaborateModuleClassDecl(ModuleItem* item, RtlirModule* mod) {
  RecordClassDecl(item, mod, class_names_, parameterized_class_names_);
  typedefs_.erase(item->name);
  td_array_dims_.erase(item->name);
  RecordNestedClassNames(*item->class_decl, item->class_decl->name, unit_,
                         class_names_, arena_);
  module_classes_[item->class_decl->name] = item->class_decl;
  ResolveClassInterfaceTypedefs(*item->class_decl, mod);
  if (!gen_block_path_.empty()) {
    mod->gen_block_classes.push_back(
        {item->class_decl, gen_block_path_, gen_prefix_scopes_});
  }
  const ScopeMap kModuleScope = BuildParamScope(mod);
  auto register_names = [&] {
    RegisterClassTypedefKeys(item->class_decl, item->class_decl->name,
                             {unit_, typedefs_, td_array_dims_, arena_});
    RegisterModuleClassParams(item->class_decl,
                              {.values = kModuleScope,
                               .specparams = specparam_names_,
                               .module = mod,
                               .scopes = gen_prefix_scopes_,
                               .typedefs = typedefs_},
                              cu_param_scope_, arena_, diag_);
  };
  auto resolve = [&](DataType& dt, SourceLoc loc) {
    ResolveTypeRef(dt, loc, mod);
  };
  const TypeRefResolver kAmongLocals = ResolverAmongLocals(mod, resolve);
  ResolveClassTypeNames(
      *item->class_decl,
      [&](DataType& dt, SourceLoc loc,
          std::span<const ProceduralLocal> locals) -> std::vector<Expr*> {
        diag_.PushSuppress();
        register_names();
        diag_.PopSuppress();
        return kAmongLocals(dt, loc, locals);
      },
      unit_, arena_);
  register_names();
  SizePropertyHandleMembers(
      *item->class_decl, item->class_decl->name,
      {typedefs_, {class_names_, covergroup_names_}, arena_});
  ResolveClassAggregateTypes(item->class_decl, typedefs_, arena_);
  const TypeRefCompareFolder kFold = RecordingInto(
      mod, {},
      [this, mod](const Expr* e) { return EvalConstTypeRefCompare(e, mod); });
  const bool kOneAnswerPerInstance = item->class_decl->params.empty();
  ResolveClassTypeRefs(*item->class_decl, kAmongLocals, unit_, arena_,
                       [&](Stmt* s, std::span<const ProceduralLocal> locals) {
                         InLocals(locals, [&] {
                           CheckDynamicElementArgsOfStmt(s, mod);
                           if (kOneAnswerPerInstance)
                             FoldTypeRefComparesOfStmt(s, kFold);
                         });
                         CarryLocalOperandDims(s, mod);
                       });
  CarryClassOperandDims(*item->class_decl, mod);
  ValidateResolvedInterfaceSignatures(item->class_decl, kModuleScope);
  ReportClassTypeParamErrors(*item->class_decl,
                             {typedefs_, unit_, class_names_}, diag_);
  auto elaborate_let = [&](ModuleItem* let) { ElaborateLetFormals(let, mod); };
  ForEachClassBodyItem(item->class_decl, [&](const ModuleItem* method) {
    for (const Stmt* s : method->func_body_stmts)
      ForEachBlockLet(s, elaborate_let);
  });
}

static bool NamesATypeParam(const DataType& type, const RtlirModule& mod) {
  return type.kind == DataTypeKind::kNamed && type.scope_name.empty() &&
         std::ranges::any_of(mod.params, [&](const RtlirParamDecl& param) {
           return param.is_type_param && param.name == type.type_name;
         });
}

static bool NamesATypedefOfANamedType(const DataType& type,
                                      const TypedefMap& typedefs) {
  const DataType* named = FindNamedType(type, typedefs);
  return named != nullptr && named->kind == DataTypeKind::kNamed;
}

ModuleItem* Elaborator::DeclarationOfInstance(ModuleItem* item,
                                              const RtlirModule& mod) {
  const DataType& type = item->data_type;
  if (NamesATypeParam(type, mod) || WritesTypeRefArgument(type))
    return arena_.Create<ModuleItem>(*item);
  auto written = written_declarations_.find(item);
  if (written != written_declarations_.end())
    return arena_.Create<ModuleItem>(*written->second);
  const bool kTakenThroughAnInterfacePort =
      !item->typedef_ifc_port.empty() ||
      (type.kind == DataTypeKind::kNamed &&
       interface_port_typedef_names_.contains(type.type_name));
  if (WritesTypeRefArgument(item->typedef_type) ||
      NamesATypedefOfANamedType(type, typedefs_) ||
      kTakenThroughAnInterfacePort) {
    written_declarations_[item] = arena_.Create<ModuleItem>(*item);
  }
  return item;
}

ModuleItem* Elaborator::TypedDeclaration(ModuleItem* item, RtlirModule* mod) {
  const bool kNamesAType = item->kind == ModuleItemKind::kTypedef;
  const bool kWrites =
      writes_a_structure_
          .try_emplace(item, WritesAStructure(kNamesAType ? item->typedef_type
                                                          : item->data_type))
          .first->second;
  ModuleItem* declared =
      ResolveArgumentTypeRefs(DeclarationOfInstance(item, *mod), mod);
  DataType& type = kNamesAType ? declared->typedef_type : declared->data_type;
  TypeOrigin here{.instance = {},
                  .block = {},
                  .specialization = type.origin.specialization};
  if (kWrites) {
    here = {.instance = *arena_.Create<std::string>(module_paths_.at(mod)),
            .block = InternedGenPrefix(),
            .specialization = nullptr};
  }
  GiveOrigin(type, here, arena_);
  return declared;
}

bool Elaborator::ElaborateDeclItem(ModuleItem* item, RtlirModule* mod) {
  auto make_implicit_net = [&](std::string_view n, SourceLoc l) {
    MaybeCreateImplicitNet(n, l, mod);
  };
  switch (item->kind) {
    case ModuleItemKind::kNetDecl:
      ElaborateNetDecl(item, mod);
      return true;
    case ModuleItemKind::kVarDecl:
      ElaborateVarDecl(TypedDeclaration(item, mod), mod);
      return true;
    case ModuleItemKind::kContAssign:
      ElaborateContAssign(item, mod);
      return true;
    case ModuleItemKind::kModuleInst:
      ElaborateInstanceWithOverrideEnums(item, mod);
      return true;
    case ModuleItemKind::kParamDecl:
      ElaborateParamDecl(item, mod);
      return true;
    case ModuleItemKind::kTypedef:
      RecordBlockType(item->name, gen_prefix_scopes_, *mod);
      ElaborateTypedef(TypedDeclaration(item, mod), mod);
      RecordBlockTypeFacts(item->name, mod);
      return true;
    case ModuleItemKind::kNettypeDecl:
      ElaborateNettypeDecl(item, mod);
      return true;
    case ModuleItemKind::kGateInst:
      CheckGateInstNameDiagnostics(item, diag_);
      DeclareInModuleNameSpace(item->gate_inst_name, item->loc);
      CreateImplicitNetsForTerminals(item->gate_terminals, item->loc,
                                     make_implicit_net);
      CheckPrimitiveTerminals(item, mod);
      ValidateBidirectionalSwitchConnections(
          item, mod, ScopedDeclarations{gen_prefix_scopes_, declared_names_},
          diag_, nettype_canonical_);
      ElaborateGateInst(item, mod, arena_, BuildParamScope(mod));
      RecordGateOutputDrivers(item);
      ResolveInterconnectPrimitiveTerminals(item->gate_terminals, mod);
      return true;
    case ModuleItemKind::kUdpInst:
      DeclareInModuleNameSpace(item->gate_inst_name, item->loc);
      CreateImplicitNetsForTerminals(item->gate_terminals, item->loc,
                                     make_implicit_net);
      CheckPrimitiveTerminals(item, mod);
      ElaborateUdpInst(item, mod);
      ResolveInterconnectPrimitiveTerminals(item->gate_terminals, mod);
      return true;
    case ModuleItemKind::kSpecparam:
      specparam_names_.insert(item->name);
      const_names_.insert(item->name);
      ElaborateSpecparam(item, mod);
      return true;
    case ModuleItemKind::kAlias:
      CreateImplicitNetsForTerminals(item->alias_nets, item->loc,
                                     make_implicit_net);
      ValidateAlias(item, mod);
      mod->aliases.push_back(
          {.nets = item->alias_nets, .gen_block_prefixes = {}});
      return true;
    case ModuleItemKind::kImportDecl:
      ApplyBodyImport(item->import_item);
      RecordImportDecl(item, mod);
      return true;
    case ModuleItemKind::kClassDecl:
      RecordBlockType(item->name, gen_prefix_scopes_, *mod);
      ElaborateModuleClassDecl(item, mod);
      return true;
    default:
      return false;
  }
}

void Elaborator::AddProcedure(ModuleItem* item, RtlirModule* mod,
                              RtlirProcessKind kind) {
  ElaborateProceduralConcurrentAssertions(item, mod, property_registry_, arena_,
                                          diag_);
  ReportUnclockedLetSampledValues(item, mod, diag_);
  std::vector<ProceduralCheckerSite> sites;
  for (CheckerInstantiationInProcedure& site :
       CheckerInstantiationsIn(item->body, diag_)) {
    ModuleItem* inst = site.stmt->decl_item;
    ModuleDecl* child = FindModuleInScope(inst->inst_module);
    if (child == nullptr) child = PackageCheckerNamedBy(inst, mod, unit_);
    if (!AdmitProceduralCheckerInstance(inst, child, mod, diag_)) continue;
    const std::unordered_set<std::string_view> kAutomatics =
        CollectItemAutomaticVarNames(item);
    if (child != nullptr) {
      ValidateProceduralCheckerActuals(inst, child, kAutomatics, diag_);
    }
    procedure_locals_[inst] = site.locals;
    ElaborateModuleInst(inst, mod);
    mod->children.back().is_procedural = true;
    mod->children.back().procedure_locals = std::move(site.locals);
    mod->children.back().procedure_automatics.assign(kAutomatics.begin(),
                                                     kAutomatics.end());
    FillInferredCheckerDefaults(mod->children.back(),
                                InferredInProcedure(item, mod), arena_);
    sites.push_back({site.stmt, ScopedName(inst->inst_name)});
  }
  bool infers = kind != RtlirProcessKind::kInitial;
  if (infers) AddInferenceCallees(item->body, mod);
  const std::unordered_set<std::string> kTasks =
      kind == RtlirProcessKind::kAlways ? ReachableTaskNames()
                                        : std::unordered_set<std::string>{};
  const ProcessBuildEnv kEnv{arena_,
                             diag_,
                             infers ? &inference_funcs_ : nullptr,
                             infers ? &const_names_ : nullptr,
                             module_global_clocking_event_,
                             &kTasks};
  const ScopeMap kScope = BuildParamScope(mod);
  ReportProcedureParamTypes(item, mod, kScope);
  AddProcess(kind, item, mod, kEnv, BuildConstantScope(mod));
  mod->processes.back().checker_instances = std::move(sites);
}

void Elaborator::ReportProcedureParamTypes(const ModuleItem* item,
                                           const RtlirModule* mod,
                                           const ScopeMap& scope) {
  const TypeShapeTables kTables{typedefs_, td_array_dims_, class_names_};
  ReportProcedureParamValueTypes(*item, {*mod, gen_prefix_scopes_},
                                 {kTables, scope, unit_}, diag_);
}

void Elaborator::QueuePending(ModuleItem* item, RtlirModule* mod) {
  pending_generates_.push_back(
      {.item = item,
       .mod = mod,
       .typedefs = typedefs_,
       .cu_param_scope = cu_param_scope_,
       .func_decls = func_decls_,
       .property_registry = property_registry_,
       .config_inst_path = config_inst_path_,
       .library = current_library_,
       .interface_inst_types = interface_inst_types_,
       .interfaces_below = interfaces_below_,
       .module_decl_path = module_decl_path_,
       .module_path = module_path_,
       .instantiating_bodies = instantiating_bodies_,
       .td_array_dims = td_array_dims_,
       .generic_port_interfaces = generic_port_interfaces_,
       .nested_module_decls = nested_module_decls_,
       .enclosing_nested_decls = enclosing_nested_decls_,
       .enclosing_scope_names = enclosing_scope_names_,
       .unit = unit_});
}

bool Elaborator::ElaborateBehavioralItem(ModuleItem* item, RtlirModule* mod) {
  const ProcessBuildEnv kNoInferenceEnv{
      .arena = arena_,
      .diag = diag_,
      .global_clocking_event = module_global_clocking_event_};
  switch (item->kind) {
    case ModuleItemKind::kInitialBlock:
      AddProcedure(item, mod, RtlirProcessKind::kInitial);
      return true;
    case ModuleItemKind::kFinalBlock:
      ReportProcedureParamTypes(item, mod, BuildParamScope(mod));
      AddProcess(RtlirProcessKind::kFinal, item, mod, kNoInferenceEnv,
                 BuildConstantScope(mod));
      return true;
    case ModuleItemKind::kAlwaysBlock:
    case ModuleItemKind::kAlwaysCombBlock:
    case ModuleItemKind::kAlwaysFFBlock:
    case ModuleItemKind::kAlwaysLatchBlock:
      AddProcedure(item, mod, MapAlwaysKind(item->always_kind));
      return true;
    case ModuleItemKind::kGenerateIf:
    case ModuleItemKind::kGenerateCase:
    case ModuleItemKind::kGenerateFor:
      QueuePending(item, mod);
      return true;
    case ModuleItemKind::kFunctionDecl:
    case ModuleItemKind::kTaskDecl:
      DeclareInModuleNameSpace(item->name, item->loc);
      ReportMisplacedOverrideSpecifiers(*item, diag_);
      ReportProcedureParamTypes(item, mod, BuildParamScope(mod));
      ValidateFunctionBody(item, ModuleSubroutineNameScope());
      ValidateFunctionArgDefaultsScope(item);
      ResolveFormalAggregateTypes(item, typedefs_, arena_);
      ElaborateSubroutineConcurrentAssertions(item, mod, property_registry_,
                                              arena_, diag_);
      mod->function_decls.push_back(WithGlobalClockSubstituted(
          item, module_global_clocking_event_, arena_));
      return true;
    case ModuleItemKind::kElabSystemTask:
      ValidateElabSystemTask(item, mod);
      return true;
    case ModuleItemKind::kDpiImport:
      if (dpi_import_names_.insert(ScopedName(item->name)).second) {
        DeclareInModuleNameSpace(item->name, item->loc);
      }
      ValidateDpiImport(item);
      mod->dpi_import_decls.push_back(item);
      return true;
    case ModuleItemKind::kLetDecl:
      ElaborateLetFormals(item, mod);
      let_names_.insert(item->name);
      mod->let_decls.push_back(item);
      if (!gen_block_path_.empty()) {
        mod->gen_block_lets.push_back(
            {item, gen_block_path_, gen_prefix_scopes_});
      }
      return true;
    case ModuleItemKind::kSpecifyBlock:
      ResolveSpecparams(*mod, BuildParamScope(mod, {}), typedefs_);
      RegisterSpecifyBlockSpecparams(item, mod,
                                     {specparam_names_, const_names_}, diag_);
      mod->specify_blocks.push_back(item);
      return true;
    case ModuleItemKind::kCovergroupDecl:
      if (!item->covergroup_extends_base.empty()) {
        diag_.Error(item->loc,
                    "a covergroup may only use 'extends' inside a class",
                    Subclause("19.3"));
      }
      covergroup_names_.insert(item->name);
      mod->let_decls.push_back(item);
      return true;
    case ModuleItemKind::kDpiExport:
      mod->dpi_export_decls.push_back(item);
      return true;
    default:
      return ElaborateAssertionItem(item, mod);
  }
}

}  // namespace delta
