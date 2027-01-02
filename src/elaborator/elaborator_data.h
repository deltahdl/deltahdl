#pragma once

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/checker_instance_binding.h"
#include "elaborator/class_ancestry.h"
#include "elaborator/compilation_unit_set.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elab_messages.h"
#include "elaborator/elaborator_bind_scope.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/final_param_values.h"
#include "elaborator/interconnect_merges.h"
#include "elaborator/module_scope_names.h"
#include "elaborator/packed_bound_rules.h"
#include "elaborator/pending_generate.h"
#include "elaborator/property_rewrite.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/rtlir_typedef_facts.h"
#include "elaborator/sensitivity.h"
#include "elaborator/sequence_bound_actuals.h"
#include "elaborator/specialization_names.h"
#include "elaborator/state_changing_calls.h"
#include "elaborator/type_eval.h"
#include "elaborator/unit_param_values.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/uwire_drivers.h"
#include "elaborator/var_array_info.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "parser/expr_substitute.h"

namespace delta {

class UnitHierHeadNames;

class Arena;
class DiagEngine;
struct ClassDecl;
struct RtlirDesign;
struct RtlirModule;
struct RtlirVariable;
struct RtlirModuleInst;
struct RtlirParamDecl;

inline constexpr int64_t kDefaultMaxGenerateIterations = 262144;
inline constexpr int64_t kDefaultMaxInstanceDepth = 4096;

struct DefparamWriterBlock {
  RtlirModule* holder;
  HierPath steps;
  const RtlirModule* element = nullptr;
  bool arrayed_interface = false;
};
using DefparamWriterBlocks =
    std::unordered_map<const RtlirModule*, DefparamWriterBlock>;

class ElaboratorData {
 public:
  using VarArrayInfo = delta::VarArrayInfo;
  using DeclaredDim = VarArrayInfo::DeclaredDim;

  struct UnsizedConcatWalk {
    RtlirModule* mod = nullptr;
    TypedefMap typedefs;
    std::unordered_map<std::string_view, std::vector<Expr*>> td_array_dims;
    std::unordered_map<std::string_view, VarArrayInfo> var_array_info;
    std::unordered_map<std::string_view, std::string_view> class_var_types;
    std::unordered_set<std::string_view> class_names;
  };

  struct PendingModuleSaver {
    PendingModuleSaver(ElaboratorData& e, const PendingGenerate& pg)
        : e_(e),
          decls_(std::exchange(e.module_decl_path_, pg.module_decl_path)),
          modules_(std::exchange(e.module_path_, pg.module_path)),
          bodies_(
              std::exchange(e.instantiating_bodies_, pg.instantiating_bodies)),
          nested_(
              std::exchange(e.nested_module_decls_, pg.nested_module_decls)),
          enclosing_nested_(std::exchange(e.enclosing_nested_decls_,
                                          pg.enclosing_nested_decls)),
          enclosing_names_(std::exchange(e.enclosing_scope_names_,
                                         pg.enclosing_scope_names)),
          calls_(std::exchange(e.inference_funcs_, InferenceFuncs{})),
          interfaces_(
              std::exchange(e.interface_inst_types_, pg.interface_inst_types)),
          below_(std::exchange(e.interfaces_below_, pg.interfaces_below)) {
      e.module_path_.back() = pg.mod;
      e.inference_funcs_.funcs = pg.func_decls;
    }
    ~PendingModuleSaver() {
      e_.module_decl_path_ = std::move(decls_);
      e_.module_path_ = std::move(modules_);
      e_.instantiating_bodies_ = std::move(bodies_);
      e_.nested_module_decls_ = std::move(nested_);
      e_.enclosing_nested_decls_ = std::move(enclosing_nested_);
      e_.enclosing_scope_names_ = std::move(enclosing_names_);
      e_.inference_funcs_ = std::move(calls_);
      e_.interface_inst_types_ = std::move(interfaces_);
      e_.interfaces_below_ = std::move(below_);
    }
    PendingModuleSaver(const PendingModuleSaver&) = delete;
    PendingModuleSaver& operator=(const PendingModuleSaver&) = delete;

   private:
    ElaboratorData& e_;
    std::vector<const ModuleDecl*> decls_;
    std::vector<const RtlirModule*> modules_;
    std::vector<std::vector<const void*>> bodies_;
    std::unordered_map<std::string_view, ModuleDecl*> nested_;
    std::unordered_map<std::string_view, ModuleDecl*> enclosing_nested_;
    std::vector<std::unordered_set<std::string_view>> enclosing_names_;
    InferenceFuncs calls_;
    std::unordered_map<std::string_view, std::string_view> interfaces_;
    std::unordered_set<std::string_view> below_;
  };

  class FinishedModuleScope {
   public:
    FinishedModuleScope(
        ElaboratorData& e, const RtlirModule& mod,
        std::unordered_map<std::string_view, std::string_view> interfaces);
    ~FinishedModuleScope();
    FinishedModuleScope(const FinishedModuleScope&) = delete;
    FinishedModuleScope& operator=(const FinishedModuleScope&) = delete;

   private:
    ElaboratorData& e_;
    const RtlirModule& mod_;
    ModuleScopeNames names_;
    std::vector<const ModuleDecl*> decls_;
    std::vector<const RtlirModule*> modules_;
    std::unordered_map<std::string_view, std::string_view> interfaces_;
    std::unordered_set<std::string_view> below_;
    std::unordered_set<std::string_view> nettype_nets_;
  };

  struct GenerateScopeSaver {
    explicit GenerateScopeSaver(ElaboratorData& e)
        : e_(e),
          prefix_(std::move(e.gen_prefix_)),
          scopes_(std::move(e.gen_prefix_scopes_)),
          path_(std::move(e.gen_block_path_)),
          consts_(std::move(e.gen_loop_consts_)),
          genvar_names_(),
          owners_(std::move(e.gen_body_owners_)) {
      e.gen_prefix_.clear();
      e.gen_prefix_scopes_.clear();
      e.gen_block_path_.clear();
      e.gen_loop_consts_.clear();
      e.gen_body_owners_.clear();
    }
    ~GenerateScopeSaver() {
      e_.gen_prefix_ = std::move(prefix_);
      e_.gen_prefix_scopes_ = std::move(scopes_);
      e_.gen_block_path_ = std::move(path_);
      e_.gen_loop_consts_ = std::move(consts_);
      e_.gen_body_owners_ = std::move(owners_);
    }
    GenerateScopeSaver(const GenerateScopeSaver&) = delete;
    GenerateScopeSaver& operator=(const GenerateScopeSaver&) = delete;
    const std::vector<const void*>& EnclosingBodies() const { return owners_; }

   private:
    ElaboratorData& e_;
    std::string prefix_;
    GenBlockPrefixes scopes_;
    HierPath path_;
    GenBlockConsts consts_;
    LocalNameFrame genvar_names_;
    std::vector<const void*> owners_;
  };

 protected:
  friend struct ItemElaborationStateSaver;
  friend struct UnitScopeTables;

  CompilationUnitSet units_;

  std::vector<std::unordered_set<std::string_view>> enclosing_scope_names_;
  std::unordered_set<std::string_view> pending_enclosing_scope_;
  bool has_pending_enclosing_scope_ = false;
  std::unordered_map<const ModuleDecl*, std::unordered_set<std::string_view>>
      nested_decl_scope_names_;
  std::unordered_map<const ModuleDecl*, std::unordered_set<std::string>>
      nested_decl_names_above_;
  void RecordNestedDeclNamesAbove(const std::vector<ModuleItem*>& items);
  void BeginNestedDeclScope(const ModuleDecl* nested,
                            std::unordered_set<std::string_view> at_instance);
  Expr* nested_default_disable_iff_ = nullptr;
  Expr* inherited_default_disable_iff_ = nullptr;
  std::vector<EventExpr> nested_default_clock_;
  std::vector<EventExpr> inherited_default_clock_;
  BoundCheckerFormals pending_checker_actuals_;
  ActualsByFormal pending_checker_tree_actuals_;
  std::unordered_map<const RtlirModule*, ActualsByFormal> checker_tree_actuals_;
  AssignedTypes pending_type_param_types_;

  std::unordered_set<std::string_view> declared_names_;
  std::unordered_set<std::string_view> dpi_import_names_;
  std::unordered_map<const RtlirModule*, ModuleScopeNames> module_scope_names_;
  void SwapModuleScopeNames(ModuleScopeNames& names);
  std::unordered_set<std::string_view> active_loop_genvars_;
  std::unordered_set<std::string_view> net_names_;
  std::unordered_map<std::string_view, SourceLoc> cont_assign_targets_;
  UwireDrivers uwire_drivers_;
  UnitUwireDrivers unit_uwire_drivers_;
  SharedUnresolvedNets shared_unresolved_nets_;
  std::unordered_map<const ModuleItem*, RtlirUnitNettypeNet> unit_nettype_nets_;
  std::unordered_map<std::string_view, SourceLoc> proc_assign_targets_;
  std::unordered_map<std::string_view, DataTypeKind> var_types_;
  std::unordered_map<std::string_view, VarArrayInfo> var_array_info_;
  std::unordered_map<std::string_view, VarArrayInfo> net_array_info_;
  std::unordered_map<std::string_view, const ModuleItem*> dpi_import_decls_;

  std::unordered_set<std::string_view> packed_array_vars_;
  std::unordered_set<std::string_view> specparam_names_;
  std::unordered_set<std::string_view> enum_var_names_;
  std::unordered_set<std::string_view> enum_member_names_;
  std::unordered_set<std::string_view> enum_keyed_arrays_;
  std::string_view inline_enum_list_key_;
  std::unordered_set<std::string_view> const_names_;
  std::unordered_set<std::string_view> const_var_names_;

  std::unordered_map<std::string_view, DataTypeKind> forward_typedef_kinds_;
  std::unordered_set<std::string_view> class_names_;
  std::unordered_set<std::string_view> covergroup_names_;
  std::unordered_map<std::string_view, const ClassDecl*> module_classes_;
  std::unordered_set<std::string_view> parameterized_class_names_;
  std::unordered_set<std::string_view> class_var_names_;
  std::unordered_map<std::string_view, std::string_view> class_var_types_;
  HandleArgs class_var_args_;
  std::unordered_set<std::string_view> var_init_names_;
  std::unordered_map<std::string_view, SourceLoc> output_port_targets_;
  std::unordered_map<std::string_view, SourceLoc> force_release_targets_;
  std::unordered_set<std::string_view> nettype_net_names_;
  std::unordered_set<std::string_view> nettype_names_;
  std::unordered_map<std::string_view, std::string_view> nettype_resolve_funcs_;
  std::unordered_map<std::string_view, std::string_view> nettype_canonical_;
  std::unordered_set<std::string_view> interconnect_names_;
  std::unordered_set<std::string_view> declared_interconnects_;
  InterconnectMerges interconnect_merges_;
  std::unordered_set<std::string_view> scalar_var_names_;
  std::unordered_set<std::string_view> real_param_names_;
  std::unordered_map<std::string_view, VarSelectShape> var_select_shapes_;
  std::unordered_set<std::string_view> task_names_;
  std::unordered_set<std::string_view> let_names_;
  std::unordered_set<std::string_view> sequence_names_;
  PropertyRegistry property_registry_;
  VaryingDefaults varying_defaults_;

  std::unordered_map<std::string_view, const ModuleItem*> func_decls_;
  InferenceFuncs inference_funcs_;
  std::vector<const ModuleDecl*> module_decl_path_;
  std::vector<std::vector<const void*>> instantiating_bodies_;
  std::vector<const RtlirModule*> module_path_;
  struct FoldedTypeRef {
    const Expr* operand = nullptr;
    const void* owner = nullptr;
    DataType folded;
  };
  std::unordered_map<std::string_view, FoldedTypeRef> folded_type_refs_;
  std::unordered_map<const Expr*, std::string_view> folded_type_ref_names_;
  std::vector<const void*> gen_body_owners_;
  std::unordered_map<const RtlirModule*, std::vector<RtlirTypeParamFacts>>
      place_type_facts_;
  std::unordered_set<std::string_view> chandle_result_funcs_;
  std::unordered_map<std::string_view, std::string_view> var_named_types_;
  std::set<std::pair<AliasBitRef, AliasBitRef>> alias_bit_pairs_;

  std::unordered_set<std::string_view> non_ansi_complete_ports_;
  std::unordered_map<std::string_view, PartialPort> non_ansi_partial_ports_;
  std::unordered_set<std::string_view> non_ansi_signed_ports_;

  std::unordered_set<std::string_view> ansi_port_names_;

  std::unordered_map<std::string_view, std::string_view> interface_inst_types_;
  std::unordered_set<std::string_view> interfaces_below_;
  std::unordered_map<std::string_view, std::string_view>
      vi_var_interface_types_;
  std::unordered_map<std::string_view, std::string_view> vi_var_modports_;
  std::unordered_map<std::string_view, DataTypeKind> vi_expr_types_;
  std::unordered_map<std::string_view, std::size_t> vi_array_dims_;

  std::unordered_map<std::string_view, std::vector<int64_t>>
      vi_var_param_values_;
  std::unordered_map<std::string_view, std::vector<int64_t>>
      interface_inst_param_values_;
  std::unordered_set<std::string_view> vi_external_defparam_insts_;

  std::unordered_set<std::string_view> checker_inst_names_;
  std::unordered_set<std::string_view> program_inst_names_;
  std::unordered_set<std::string_view> auto_task_func_names_;
  std::unordered_map<std::string_view, ModuleDecl*> nested_module_decls_;
  std::unordered_map<std::string_view, ModuleDecl*> enclosing_nested_decls_;
  std::unordered_map<std::string_view, ModuleDecl*>
      pending_enclosing_nested_decls_;
  std::unordered_map<std::string_view, ModuleDecl*> NestedDeclsSeenInside()
      const;
  void TakeNestedDeclInheritance();

  ProvidedNameCache pkg_provided_names_;
  std::shared_ptr<const UnitHierHeadNames> unit_hier_head_names_;

  std::unordered_map<std::string_view, std::pair<std::string_view, SourceLoc>>
      explicit_imports_;

  std::vector<std::string_view> wildcard_packages_;

  std::unordered_map<std::string_view, SourceLoc> wildcard_claimed_;

  std::unordered_map<const ModuleItem*, std::vector<std::string_view>>
      procedure_locals_;

  struct ClockingSignalInfo {
    Direction direction;
    std::vector<std::string_view> associated;
  };
  std::unordered_map<std::string_view,
                     std::unordered_map<std::string_view, ClockingSignalInfo>>
      clocking_signals_;

  bool global_clocking_in_scope_ = false;

  struct GlobalClockingScope {
    const std::vector<EventExpr>* events = nullptr;
    std::string inst_path;
  };
  std::vector<GlobalClockingScope> global_clocking_scopes_;

  const std::vector<EventExpr>* module_global_clocking_event_ = nullptr;

  std::vector<PendingGenerate> pending_generates_;
  std::vector<UnsizedConcatWalk> unsized_concat_walks_;

  struct DefparamSite {
    const ModuleItem* item;
    std::string_view prefix;
    GenBlockPrefixes scopes;
    GenBlockConsts consts;
    HierPath path;
  };

  std::unordered_map<RtlirModule*, std::vector<DefparamSite>>
      generate_defparams_;

  std::unordered_set<const BindDirective*> generate_binds_;

  std::set<
      std::tuple<RtlirModule*, const ModuleItem*, size_t, std::string_view>>
      applied_defparams_;
  std::unordered_set<const RtlirModule*> defparam_resized_modules_;
  ModulePaths module_paths_;
  FinalParamValues final_param_values_;
  std::vector<Expr*> names_bound_outward_;
  OpenPackedBounds open_packed_bounds_;

  DefparamWriterBlocks defparam_writer_blocks_;
  void IsolateArrayElement(const RtlirModule& parent, RtlirModuleInst& elem,
                           Arena& arena);
  void IsolateArrayElements(RtlirModule& mod, Arena& arena,
                            const CompilationUnit& unit);
  bool WritesDefparams(const CompilationUnit& unit);
  std::optional<bool> declares_defparams_;
  struct BlockParamDefparam {
    Expr* value;
    const ScopeMap& scope;
    SourceLoc loc;
    DiagEngine& diag;
    Arena& arena;
  };
  bool ApplyBlockParamDefparam(RtlirModule* mod, const HierPath& writer,
                               const HierPath& path,
                               const BlockParamDefparam& d);
  RtlirModule* CopyModuleTree(
      RtlirModule* mod, Arena& arena,
      std::unordered_map<const RtlirModule*, RtlirModule*>& copies);
  std::vector<RtlirModule*> defparam_top_roots_;
  std::vector<const ModuleDecl*> top_decls_;

  std::unordered_map<std::string_view, const ModuleItem*>
      deferred_subroutine_map_;

  std::string gen_prefix_;
  std::vector<std::string_view> gen_prefix_scopes_;
  HierPath gen_block_path_;

  std::vector<std::pair<std::string_view, int64_t>> gen_loop_consts_;

  ElabMessages elab_messages_;

  std::vector<std::string> library_order_;

  bool library_order_strict_ = false;

  int64_t max_generate_iterations_ = kDefaultMaxGenerateIterations;

  int64_t max_instance_depth_ = kDefaultMaxInstanceDepth;
  std::unordered_set<const ModuleDecl*> endless_modules_;

  struct CellUseOverride {
    std::string src_lib;
    std::string use_lib;
    std::string use_cell;
  };
  std::unordered_map<std::string, CellUseOverride> cell_clause_use_overrides_;

  std::vector<std::pair<std::string, const ConfigDecl*>> config_delegations_;
  std::unordered_map<std::string, const ConfigDecl*> cell_config_delegations_;

  std::unordered_map<std::string, std::vector<std::string>>
      cell_clause_liblist_overrides_;

  std::vector<std::pair<std::string, std::vector<std::string>>>
      instance_liblist_overrides_;

  std::vector<std::tuple<std::string, std::string, std::string>>
      instance_use_overrides_;

  std::vector<std::tuple<std::string, std::string, std::string>>
      instance_bind_overrides_;

  bool ReportConfigRuleBindingNothing(CompilationUnit* unit,
                                      const ModuleItem* item,
                                      DiagEngine& diag) const;
  std::optional<std::pair<std::string, std::string>> UseTargetInForce(
      CompilationUnit* unit, const std::string& path,
      std::string_view name) const;

  struct ConfigParamOverride {
    std::string inst_path;
    bool reset_all = false;
    std::vector<std::pair<std::string_view, Expr*>> params;
    SourceLoc loc;
  };
  std::vector<ConfigParamOverride> instance_param_overrides_;
  std::vector<ConfigParamOverride> cell_param_overrides_;

  ScopeMap config_localparam_scope_;

  std::unordered_map<std::string, ScopeMap> config_ancestor_scopes_;

  std::vector<std::pair<std::string, std::vector<std::string>>>
      cell_liblist_bindings_;
  void RecordCellClauseListBinding(std::string_view cell);
  const std::vector<std::string>* SelectedLiblist(std::string_view name) const;

  struct ConfigRuleTables {
    std::vector<std::string> library_order;
    bool library_order_strict = false;
    decltype(cell_clause_use_overrides_) cell_uses;
    decltype(cell_clause_liblist_overrides_) cell_liblists;
    decltype(instance_liblist_overrides_) instance_liblists;
    decltype(instance_use_overrides_) instance_uses;
    decltype(instance_bind_overrides_) instance_binds;
    decltype(instance_param_overrides_) instance_params;
    decltype(cell_param_overrides_) cell_params;
    ScopeMap localparams;
    decltype(cell_liblist_bindings_) cell_liblist_bindings;
    decltype(config_delegations_) delegations;
    decltype(cell_config_delegations_) cell_delegations;
    std::string_view config;
  };
  std::vector<ConfigRuleTables> enclosing_config_rules_;
  std::string_view active_config_;

  std::string current_inst_path_;
  std::string config_inst_path_;
  std::string current_library_;
  bool in_config_elaboration_ = false;

  TypedefMap typedefs_;
  TypedefMap all_typedefs_;
  std::unordered_set<std::string_view> aggregate_typedef_names_;
  std::unordered_set<const Expr*> assoc_typedef_dims_;
  std::unordered_map<const Expr*, uint64_t> fixed_typedef_dim_widths_;
  std::unordered_map<std::string_view, std::vector<Expr*>> td_array_dims_;
  std::unordered_set<std::string_view> cu_scope_names_;
  std::unordered_set<std::string_view> anonymous_program_names_;
  ScopeMap cu_param_scope_;
  ScopeMap all_cu_param_scope_;
  std::unordered_map<std::string_view, std::vector<Expr*>> all_td_array_dims_;

  ScopeMap replicate_multiplier_scope_;

  ScopeMap streaming_slice_size_scope_;

  ScopeMap array_query_dim_scope_;
  ScopeMap array_arg_dim_scope_;

  ScopeMap pla_ascending_scope_;

  ScopeMap procedural_typedef_scope_;

  UnitParamValues unit_param_values_;

  std::unordered_map<const ModuleItem*, const ModuleItem*>
      written_declarations_;
  std::unordered_map<const ModuleItem*, bool> writes_a_structure_;

  WritersOfModules writers_;
  std::unordered_map<const ModuleItem*, std::vector<Writer>> outer_writers_;
  SpecializationNames specialization_names_;

  std::vector<ModuleItem*> argument_typedefs_;
  StateChangingCalls state_changing_calls_;

  std::unordered_map<std::string_view, std::string_view>
      pending_generic_port_interfaces_;
  std::vector<std::unordered_map<std::string_view, std::string_view>>
      generic_port_interfaces_;
  std::unordered_set<std::string_view> interface_port_typedef_names_;
};

}  // namespace delta
