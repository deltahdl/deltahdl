#pragma once

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <ostream>
#include <random>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/design_scope_record.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/assert_control_log.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/clocking.h"
#include "simulator/component_names.h"
#include "simulator/cover_results.h"
#include "simulator/coverage.h"
#include "simulator/coverage_control.h"
#include "simulator/covergroup_instance.h"
#include "simulator/dpi_runtime.h"
#include "simulator/file_monitor.h"
#include "simulator/instance_prefix_override.h"
#include "simulator/net.h"
#include "simulator/output_log.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context_file_tables.h"
#include "simulator/sim_context_name_tables.h"
#include "simulator/sim_context_random_stability.h"
#include "simulator/sim_context_scope_stack.h"
#include "simulator/sim_context_type_ref_compares.h"
#include "simulator/sim_context_types.h"
#include "simulator/specify.h"
#include "simulator/sva_engine_sampling.h"
#include "simulator/sync_objects.h"
#include "simulator/unit_scopes.h"
#include "simulator/variable.h"
#include "simulator/vcd_dump_state.h"
#include "simulator/vcd_writer.h"

namespace delta {

class DiagEngine;
class SpecifyManager;
struct DataType;
struct ModuleItem;
struct Process;
struct Stmt;
struct StructMember;

using CalleeFormalKey =
    std::tuple<const FunctionArg*, const ClassTypeInfo*, std::string>;

class SimContext : public DeclaredNameTables,
                   public RandomStability,
                   public ScopeStack,
                   public TypeRefCompares {
 public:
  SimContext(Scheduler& sched, Arena& arena, DiagEngine& diag,
             uint32_t seed = 0)
      : scheduler_(sched), arena_(arena), diag_(diag), default_seed_(seed) {
    scheduler_.SetContext(this);
    running_unit_scope_ = [this] { return ActiveUnitScope(); };
    running_place_prefixes_ = [this] { return PlacePrefixesHere(); };
  }

  ~SimContext();

  Variable* FindVariable(std::string_view name);
  Variable* FindInGenerateBlock(const std::string& inst_prefix,
                                std::string_view name);
  std::vector<std::string> ActiveGenBlocks() const;
  std::string EnclosingScopeKey(std::string_view& name) const;
  std::string_view StorageKeyOfMark(std::string_view name);
  const EnumTypeInfo* EnumTypeOfVariable(std::string_view name) const;
  Variable* FindInEnclosingScope(std::string_view& name);
  Variable* FindRootedVariable(std::string_view name);
  void SetLoweringGenPrefixes(const std::vector<std::string>* prefixes) {
    lowering_gen_prefixes_ = prefixes;
  }
  const std::vector<std::string>* ExchangeLoweringGenPrefixes(
      const std::vector<std::string>* prefixes) {
    return std::exchange(lowering_gen_prefixes_, prefixes);
  }

  Variable* CreateVariable(std::string_view name, uint32_t width);

  void AliasVariable(std::string_view alias_name, std::string_view target_name);
  void AliasVariable(std::string_view alias_name, Variable* target);
  Variable* NewNullEvent();
  void NullifyEventVariable(std::string_view name);

  Net* FindNet(std::string_view name);
  Net* CreateNet(std::string_view name, NetType type, uint32_t width,
                 const NetSpec& spec = {});

  void AliasNet(std::string_view alias_name, std::string_view target_name);

  Scheduler& GetScheduler() { return scheduler_; }
  Arena& GetArena() { return arena_; }
  DiagEngine& GetDiag() { return diag_; }
  SimTime CurrentTime() const { return scheduler_.CurrentTime(); }

  void RequestStop() { stop_requested_ = true; }
  bool StopRequested() const { return stop_requested_; }

  void RequestFinish();
  bool FinishRequested() const { return finish_requested_; }
  void NoteRuntimeError() { ++runtime_error_count_; }
  bool HasRuntimeErrors() const { return runtime_error_count_ > 0; }

  void SetInteractiveScope(std::string_view name);
  const std::string& InteractiveScope() const { return interactive_scope_; }
  void RegisterDesignScope(DesignScope scope);
  const DesignScope* FindDesignScope(std::string_view name) const;
  bool IsHierarchicalScope(std::string_view name) const;

  std::vector<std::string> HierarchicalScopesUnder(std::string_view scope,
                                                   bool recursive) const;

  void RegisterScopeVariables(std::string_view scope, ScopeVariableSet set);
  const ScopeVariableSet* ScopeVariables(std::string_view scope) const;

  std::ostream& Out() { return log_.Out(); }
  OutputLog& Log() { return log_; }

  CoverageControlState& GetCoverageControlState() { return coverage_control_; }

  void RegisterProgramInitial(uint32_t program_block_id, Process* proc);
  void OnProgramInitialComplete(Process* proc);
  void ExitProgramBlock(uint32_t program_block_id);
  bool ProgramsEnded() const { return programs_ended_; }

  void SetDelayMode(DelayMode mode) { delay_mode_ = mode; }
  DelayMode GetDelayMode() const { return delay_mode_; }

  void SetGlobalPrecision(TimeUnit u);
  TimeUnit GlobalPrecision() const { return global_precision_; }
  TimeUnit StepTimeUnit() const { return global_precision_; }

  const TimeFormatSpec& GetTimeFormat() const { return time_format_; }
  void SetTimeFormat(const TimeFormatSpec& spec);

  void SetCurrentTimeScale(const TimeScale& ts) { current_timescale_ = ts; }
  const TimeScale& CurrentTimeScale() const { return current_timescale_; }

  void SetCurrentScopeName(std::string_view name);
  const std::string& CurrentScopeName() const { return current_scope_name_; }

  void SetCompUnitTimeScale(const TimeScale& ts) { compunit_timescale_ = ts; }
  const TimeScale& CompUnitTimeScale() const { return compunit_timescale_; }

  void SetScopeTimeScale(std::string_view name, const TimeScale& ts);
  const TimeScale* FindScopeTimeScale(std::string_view name) const;

  void RegisterFinalProcess(Process* proc);
  void RunFinalBlocks();

  const ModuleItem* EnterSubroutinePackage(const ModuleItem* func);
  void PushStaticScope(std::string_view func_name);
  void PopStaticScope(std::string_view func_name);
  std::string_view StaticFrameKey(std::string_view name);

  Logic4Vec* SetRsReturnSlot(Logic4Vec* slot);
  Logic4Vec* RsReturnSlot() const { return rs_return_slot_; }

  std::vector<std::string> PackageFrameKeys(std::string_view name) const;
  std::vector<std::string> ScopedObjectKeys(std::string_view name) const;
  Variable* FindInPackageScope(std::string_view name);
  ModuleItem* FindFunctionInPackageScope(std::string_view name);
  bool IsUnitPathFromRoot(std::string_view name);
  Variable* FindUnitPathVariable(std::string_view name);
  Variable* CreateLocalVariable(std::string_view name, uint32_t width,
                                bool is_signed = false);

  Variable* FindStaticFuncVar(std::string_view func_name,
                              std::string_view var_name);

  void SaveStaticFuncVar(std::string_view func_name, std::string_view var_name,
                         Variable* var);
  void SaveStaticElements(std::string_view frame, std::string_view array);
  void AliasStaticElements(std::string_view frame, std::string_view array);

  void EnterFunction() { ++function_depth_; }
  void ExitFunction();
  bool InFunction() const { return function_depth_ > 0; }

  void PushQueueRefFrame();
  void RecordQueueRef(const QueueRefBinding& binding);
  std::vector<QueueRefBinding> PopQueueRefFrame();

  void PushAssocRefFrame();
  void RecordAssocRef(const AssocRefBinding& binding);
  std::vector<AssocRefBinding> PopAssocRefFrame();

  VcdDumpState& Vcd() { return vcd_; }

  VcdWriter* OpenVcdDump(std::string_view top_scope, bool wait_for_dumpvars,
                         VcdFileType type);
  VcdWriter* OpenVcdDumpFromTask(VcdFileType type);
  void CloseVcdDump();
  void CloseDumpportsDump();

  SpecifyManager* GetSpecifyManager() { return specify_manager_; }
  SpecifyManager& AcquireSpecifyManager();

  void RegisterVcdSignals(VcdWriter& vcd);
  void RegisterVcdPackageSignals(VcdWriter& vcd);
  void RegisterVcdSignalsOf(VcdWriter& vcd, bool packages);
  bool IsVcdPackageVariable(std::string_view name) const;
  bool IsUndumpableVcdName(std::string_view name) const;

  DpiRuntime* GetDpiRuntime() { return dpi_runtime_; }

  DpiRuntime& AcquireDpiRuntime();

  void SetCurrentProcess(Process* proc);
  void SwitchScopesTo(Process* proc);
  Process* CurrentProcess() const { return current_process_; }
  Process* CallingProcess() const;
  bool IsReactiveContext() const;

  void SetLoweringInstancePrefix(std::string_view prefix);
  void SetLoweringGenBlockName(std::string name) {
    lowering_gen_block_name_ = std::move(name);
  }
  std::string_view LoweringGenBlockName() const {
    return lowering_gen_block_name_;
  }

  std::string ActiveInstancePrefix() const;
  std::string_view ActiveGenBlockPrefix() const;
  UnitScopes& Units() { return units_; }
  std::string ActiveUnitScope() const;
  static std::string_view GenBlockPrefixOf(const Process& proc);
  static size_t GenBlockDepthOf(const Process& proc);
  std::optional<bool> TypeRefCompareHere(const Expr* expr) const;
  std::string PlacePrefixHere() const;
  std::vector<std::string> PlacePrefixesHere() const;

  InstancePrefixOverrideSlot InstancePrefixOverride() {
    return {.state = prefix_override_, .running = current_process_};
  }

  void SetDisableTarget(std::string_view name) { disable_target_ = name; }
  std::string_view GetDisableTarget() const { return disable_target_; }
  void ClearDisableTarget() { disable_target_ = {}; }

  void RegisterNamedScope(std::string_view name, Process* proc);
  void UnregisterNamedScope(std::string_view name, Process* proc);
  const std::vector<Process*>& FindNamedScopeProcesses(
      std::string_view name) const;

  void RegisterOutermostScope(const std::string& key, Process* proc);
  const std::vector<Process*>& FindOutermostScopeProcesses(
      const std::string& key) const;

  void PushActiveNamedScope(std::string_view name);
  void PopActiveNamedScope() { active_scope_stack_.pop_back(); }
  const std::vector<std::string_view>& ActiveNamedScopes() const;
  std::vector<std::string_view> NamedScopePath() const;

  void AddPendingViolation(SourceLoc loc, std::string msg, Subclause subclause,
                           CaseQualifier qual = CaseQualifier::kUnique);
  void FlushPendingViolations();

  void FlushPendingDeferredReports();

  uint64_t CurrentDeferredReportGeneration() const;

  const std::unordered_map<std::string_view, Variable*>& GetVariables() const {
    return variables_;
  }

  const std::unordered_map<std::string_view, Net*>& GetNets() const {
    return nets_;
  }

  std::unordered_map<uint64_t, StochasticQueue>& StochasticQueues() {
    return stochastic_queues_;
  }

  uint32_t Urandom32();
  void SeedUrandom(uint32_t seed);
  uint32_t UrandomRange(uint32_t min_val, uint32_t max_val);

  std::mt19937& ActiveRng();

  uint32_t DrawSeedForChild();

  void RegisterArray(std::string_view name, const ArrayInfo& info);

  void RegisterLocalArray(std::string_view name, const ArrayInfo& info);

  void RegisterArrayInScope(std::string_view name, const ArrayInfo& info);

  void RegisterStringVariable(std::string_view name);
  bool IsStringVariable(std::string_view name);
  ArrayInfo* FindArrayInfo(std::string_view name);
  const ArrayInfo* FindArrayInfo(std::string_view name) const;

  QueueObject* CreateQueue(std::string_view name, uint32_t elem_width,
                           int32_t max_size = -1, bool is_4state = true);
  QueueObject* FindQueue(std::string_view name);
  void AliasQueue(std::string_view alias_name, std::string_view target_name);

  AssocArrayObject* CreateAssocArray(std::string_view name, uint32_t elem_width,
                                     bool is_string_key,
                                     const AssocArraySpec& spec = {});
  AssocArrayObject* FindAssocArray(std::string_view name);
  void AliasAssocArray(std::string_view alias_name,
                       std::string_view target_name);

  std::vector<QueueObject*>& DynMemberTable() { return dyn_member_queues_; }
  const std::vector<QueueObject*>& DynMemberTable() const {
    return dyn_member_queues_;
  }
  std::vector<AssocArrayObject*>& AssocMemberTable() { return assoc_members_; }
  const std::vector<AssocArrayObject*>& AssocMemberTable() const {
    return assoc_members_;
  }

  void SetVariableTag(std::string_view var_name, std::string_view tag);
  std::string_view GetVariableTag(std::string_view var_name) const;

  void RegisterInstanceBinding(std::string_view prefix,
                               std::string_view library, std::string_view cell);
  std::string_view FindInstanceBinding(std::string_view prefix) const;

  void SetDeferredBindingScope(std::optional<std::string> prefix);
  const std::optional<std::string>& DeferredBindingScope() const;

  std::string ResolveInstanceScope(std::string_view ident) const;

  void AddPlusArg(std::string arg);
  const std::vector<std::string>& GetPlusArgs() const { return plus_args_; }

  static constexpr uint32_t kFdMsb = 0x80000000u;
  static constexpr uint32_t kStdinFd = 0x80000000u;
  static constexpr uint32_t kStdoutFd = 0x80000001u;
  static constexpr uint32_t kStderrFd = 0x80000002u;

  uint32_t OpenFile(std::string_view filename, std::string_view mode);
  uint32_t OpenMcd(std::string_view filename);
  void CloseFile(uint32_t descriptor);
  FILE* GetFileHandle(uint32_t fd);
  bool IsFdReadable(uint32_t fd);
  std::vector<FILE*> GetMcdFiles(uint32_t mcd);

  void SetFileIoError(uint32_t fd, int32_t code, std::string msg);
  void ClearFileIoError(uint32_t fd);
  const FileIoError* GetFileIoError(uint32_t fd) const;

  void SetFdEofDetected(uint32_t fd, bool detected);
  bool FdEofDetected(uint32_t fd) const;
  std::string& FdPushback(uint32_t fd) { return files_.pushback[fd]; }
  std::vector<std::unique_ptr<FileMonitor>>& FileMonitors() {
    return files_.monitors;
  }
  SimFileTables& FileTables() { return files_; }
  std::unordered_map<std::string, std::function<void(char)>>&
  UdpStateSetters() {
    return udp_state_setters_;
  }

  SemaphoreObject* CreateSemaphore(std::string_view name, int32_t keys);
  SemaphoreObject* FindSemaphore(std::string_view name);
  SemaphoreObject** SemaphoreSlot(std::string_view name);
  MailboxObject** MailboxSlot(std::string_view name);
  void AliasSemaphore(std::string_view alias_name,
                      std::string_view target_name);

  MailboxObject* CreateMailbox(std::string_view name, int32_t bound);
  MailboxObject* FindMailbox(std::string_view name);
  void AliasMailbox(std::string_view alias_name, std::string_view target_name);

  void SetEventTriggered(std::string_view name);
  bool IsEventTriggered(std::string_view name) const;

  void RegisterClassType(std::string_view name, ClassTypeInfo* info);
  ClassTypeInfo* FindClassType(std::string_view name) const;
  ClassTypeInfo* NestedClassType(const ClassTypeInfo* cls,
                                 std::string_view name) const;
  const ClassTypeInfo* MethodClass(const ModuleItem* method) const;
  std::string SetClassInstanceScope(std::string scope);
  const std::string& ClassInstanceScope() const { return class_scope_; }
  ClassTypeInfo* ExactClassType(std::string_view name);
  std::vector<ClassTypeInfo*> RegisteredClassTypes(bool all = false) const;
  void SetVariableClassType(std::string_view var, std::string_view type);
  std::string_view GetVariableClassType(std::string_view var) const;
  void SetVariableClassActuals(std::string_view var,
                               const std::vector<DataType>* actuals);
  const std::vector<DataType>* VariableClassActuals(std::string_view var) const;
  void SetVariableStructType(std::string_view var, std::string_view type);
  const StructTypeInfo* GetVariableStructType(std::string_view var) const;
  std::string_view VariableStructTypeName(std::string_view var) const;

  ClassObject& AdoptClassObject(std::unique_ptr<ClassObject> obj);
  ClassObject* GetClassObject(uint64_t handle) const;

  void CollectGarbage();

  void RegisterWeakReference(WeakReference* wr);

  uint64_t AllocateWeakReference(uint64_t referent_handle, Arena& arena);
  WeakReference* FindWeakReferenceByHandle(uint64_t handle) const;

  uint64_t RegisterProcessHandle(Process* proc);
  Process* FindProcessByHandle(uint64_t handle) const;

  void PushThis(ClassObject* obj);
  void PopThis();
  ClassObject* ConstraintCallerThis() const { return constraint_caller_this_; }
  ClassObject* SetConstraintCallerThis(ClassObject* obj);
  ClassObject* CurrentThis() const;
  void CopyCarriedStacksTo(Process& child) const;
  uint64_t CurrentThisHandle() const;

  void NotifyClassHandleWatchers(uint64_t handle);

  uint64_t SwapClassWatchHold(uint64_t handle) {
    std::swap(handle, class_watch_hold_);
    return handle;
  }

  void PushMethodClass(const ClassTypeInfo* cls);
  void PopMethodClass();
  const ClassTypeInfo* CurrentMethodClass() const;
  bool MethodPropertyHides(std::string_view name) const;

  bool EvaluatesAConstant() const { return evaluates_a_constant_; }
  void EvaluateAConstant(bool is_constant) {
    evaluates_a_constant_ = is_constant;
  }

  ImmediateCoverResults& ImmediateCovers() { return immediate_covers_; }
  ConcurrentCoverResults& ConcurrentCovers() { return concurrent_covers_; }

  AssertControlLog& AssertControls() { return assert_controls_; }

  class ClockingManager* GetClockingManager() { return clocking_mgr_; }
  ClockingManager& AcquireClockingManager();

  class CoverageDB& CoverageData();
  CovergroupTable& Covergroups();

  void SetDeferredArgSnapshot(const Expr* arg, const Logic4Vec& val);
  const Logic4Vec* FindDeferredArgSnapshot(const Expr* arg) const;
  void ClearDeferredArgSnapshot(const Expr* arg);
  std::unordered_map<const Expr*, Logic4Vec> ExchangeDeferredArgSnapshots(
      std::unordered_map<const Expr*, Logic4Vec> snapshots);

  AssertionSampleStore& AssertionSamples() { return assertion_samples_; }

  ComponentNames& Components() { return component_names_; }

  std::unordered_map<const Expr*, Expr*>& ParenFreeCalls() {
    return paren_free_calls_;
  }
  std::unordered_map<const Stmt*, const Stmt*>& ClassTypedefShapedDecls() {
    return class_typedef_shaped_decls_;
  }
  std::map<std::pair<const Expr*, const FunctionArg*>, const Stmt*>&
  StagedActualDecls() {
    return staged_actual_decls_;
  }
  std::map<CalleeFormalKey, FunctionArg>& CalleeFormals() {
    return callee_formals_;
  }
  std::map<CalleeFormalKey, std::optional<FunctionArg>>& CalleeShapedFormals() {
    return callee_shaped_formals_;
  }
  std::unordered_map<const Expr*, const Stmt*>& StagedActualWritebacks() {
    return staged_actual_writebacks_;
  }
  std::unordered_map<const Expr*, const ModuleItem*>& BlockTypeNameOperands() {
    return block_type_name_operands_;
  }
  std::unordered_map<const DataType*, size_t>& SignedElementDepths() {
    return signed_element_depths_;
  }
  std::unordered_map<const StructMember*, std::optional<size_t>>&
  SignedMemberParts() {
    return signed_member_parts_;
  }
  void RecordLocalArrayTypeKey(const Expr* name, std::string_view key) {
    local_array_type_keys_[name] = key;
  }
  std::string_view FindLocalArrayTypeKey(const Expr* name) const {
    auto it = local_array_type_keys_.find(name);
    return it == local_array_type_keys_.end() ? std::string_view() : it->second;
  }

  void SetActiveMonitor(const Expr* call);
  const Expr* ActiveMonitor() const { return active_monitor_; }

  void SetMonitorCaller(std::shared_ptr<Process> caller);
  Process* MonitorCaller() const { return monitor_caller_.get(); }
  uint64_t MonitorGeneration() const { return monitor_generation_; }

  void SetMonitorEnabled(bool on) { monitor_enabled_ = on; }
  bool MonitorEnabled() const { return monitor_enabled_; }

  bool MonitorDisplayPending() const { return monitor_display_pending_; }
  void SetMonitorDisplayPending(bool pending);

  const Logic4Vec* MonitorLastValue(Variable* var) const;
  void SetMonitorLastValue(Variable* var, const Logic4Vec& value);

 private:
  std::string RecordedInstanceKey(const std::string& path) const;
  std::string InstanceKeyOf(const std::string& path) const;
  Scheduler& scheduler_;
  Arena& arena_;
  DiagEngine& diag_;
  uint32_t default_seed_;
  std::unordered_map<std::string_view, Variable*> variables_;
  std::unordered_map<std::string_view, Net*> nets_;
  Logic4Vec* rs_return_slot_ = nullptr;

  std::vector<Process*> final_processes_;
  void RecordVcdTimestep(VcdWriter* writer);
  void CloseOneVcdDump(VcdDump& dump);
  VcdDumpState vcd_;
  SpecifyManager* specify_manager_ = nullptr;
  std::unique_ptr<SpecifyManager> owned_specify_manager_;
  std::unique_ptr<DpiRuntime> owned_dpi_runtime_;
  DpiRuntime* dpi_runtime_ = nullptr;
  Process* current_process_ = nullptr;
  const std::vector<std::string>* lowering_gen_prefixes_ = nullptr;
  std::string lowering_inst_prefix_;
  std::string lowering_gen_block_name_;
  UnitScopes units_;
  InstancePrefixOverrideState prefix_override_;
  bool stop_requested_ = false;
  bool finish_requested_ = false;
  uint32_t runtime_error_count_ = 0;
  std::string interactive_scope_;
  std::unordered_map<std::string, DesignScope> design_scopes_;
  std::unordered_map<std::string, ScopeVariableSet> scope_variables_;
  OutputLog log_;
  CoverageControlState coverage_control_;

  std::unordered_map<const Expr*, Logic4Vec> deferred_arg_snapshots_;

  AssertionSampleStore assertion_samples_;
  ComponentNames component_names_;
  std::unordered_map<const Expr*, Expr*> paren_free_calls_;
  std::unordered_map<const Stmt*, const Stmt*> class_typedef_shaped_decls_;
  std::map<std::pair<const Expr*, const FunctionArg*>, const Stmt*>
      staged_actual_decls_;
  std::map<CalleeFormalKey, FunctionArg> callee_formals_;
  std::map<CalleeFormalKey, std::optional<FunctionArg>> callee_shaped_formals_;
  std::unordered_map<const Expr*, const Stmt*> staged_actual_writebacks_;
  std::unordered_map<const Expr*, const ModuleItem*> block_type_name_operands_;
  std::unordered_map<const DataType*, size_t> signed_element_depths_;
  std::unordered_map<const StructMember*, std::optional<size_t>>
      signed_member_parts_;
  std::unordered_map<const Expr*, std::string_view> local_array_type_keys_;

  const Expr* active_monitor_ = nullptr;
  std::shared_ptr<Process> monitor_caller_;
  uint64_t monitor_generation_ = 0;
  bool monitor_enabled_ = true;
  bool monitor_display_pending_ = false;
  std::unordered_map<Variable*, Logic4Vec> monitor_last_values_;

  uint32_t pending_program_initials_ = 0;
  bool programs_ended_ = false;

  std::unordered_map<uint32_t, std::vector<Process*>>
      program_initials_by_block_;
  DelayMode delay_mode_ = DelayMode::kTyp;
  TimeUnit global_precision_ = TimeUnit::kNs;
  TimeFormatSpec time_format_;
  bool time_format_explicit_ = false;
  TimeScale current_timescale_;
  std::string current_scope_name_;
  TimeScale compunit_timescale_;
  std::unordered_map<std::string, TimeScale> scope_timescales_;
  std::vector<std::string> plus_args_;
  SimFileTables files_;
  std::unordered_map<std::string, std::function<void(char)>> udp_state_setters_;
  void EnsureStdioDescriptors();

  std::unordered_map<std::string_view, ArrayInfo> array_infos_;
  std::unordered_map<uint64_t, StochasticQueue> stochastic_queues_;
  std::unordered_map<std::string_view, QueueObject*> queues_;
  std::unordered_map<std::string_view, AssocArrayObject*> assoc_arrays_;
  std::vector<QueueObject*> dyn_member_queues_ = {nullptr};
  std::vector<AssocArrayObject*> assoc_members_ = {nullptr};
  std::map<std::string, std::string, std::less<>> var_tags_;
  std::unordered_map<std::string_view, SemaphoreObject*> semaphores_;
  std::unordered_map<std::string_view, MailboxObject*> mailboxes_;
  std::unordered_map<std::string_view, uint64_t> event_triggered_;
  std::unordered_map<std::string_view, ClassTypeInfo*> class_types_;
  std::unordered_map<const ModuleItem*, const ClassTypeInfo*> method_classes_;
  std::string class_scope_;
  bool instance_classes_ = false;
  std::string_view ClassTypeStoredAs(std::string_view key) const;
  std::unordered_map<std::string_view, std::string_view> var_class_types_;
  uint64_t class_watch_hold_ = kNullClassHandle;
  std::unordered_map<uint64_t, std::unique_ptr<ClassObject>> class_objects_;
  uint64_t next_handle_id_ = kClassHandleMark | 1U;
  std::unordered_set<WeakReference*> weak_references_;
  std::unordered_map<uint64_t, WeakReference*> weak_ref_by_handle_;
  std::unordered_map<uint64_t, Process*> process_handles_;
  int function_depth_ = 0;
  std::vector<ClassObject*> this_stack_;
  ClassObject* constraint_caller_this_ = nullptr;
  std::vector<const ClassTypeInfo*> method_class_stack_;
  std::vector<std::vector<QueueRefBinding>> queue_ref_stack_;
  std::vector<std::vector<AssocRefBinding>> assoc_ref_stack_;

  std::unordered_map<std::string, std::string> instance_bindings_;
  std::optional<std::string> deferred_binding_scope_;

  ImmediateCoverResults immediate_covers_;
  bool evaluates_a_constant_ = false;
  ConcurrentCoverResults concurrent_covers_;

  AssertControlLog assert_controls_;

  class ClockingManager* clocking_mgr_ = nullptr;
  std::unique_ptr<ClockingManager> owned_clocking_manager_;
  std::unique_ptr<class CoverageDB> owned_coverage_db_;
  std::unique_ptr<CovergroupTable> covergroups_;
  std::string_view disable_target_;
  std::unordered_map<std::string, std::vector<Process*>> named_scope_map_;
  std::unordered_map<std::string, std::vector<Process*>> outermost_scope_map_;
  static const std::vector<Process*> kEmptyNamedScopeList;
  std::vector<std::string_view> active_scope_stack_;
};

class ConstantEvaluation {
 public:
  ConstantEvaluation(SimContext& ctx, bool is_constant)
      : ctx_(ctx), before_(ctx.EvaluatesAConstant()) {
    ctx_.EvaluateAConstant(before_ || is_constant);
  }
  ~ConstantEvaluation() { ctx_.EvaluateAConstant(before_); }
  ConstantEvaluation(const ConstantEvaluation&) = delete;
  ConstantEvaluation& operator=(const ConstantEvaluation&) = delete;
  ConstantEvaluation(ConstantEvaluation&&) = delete;
  ConstantEvaluation& operator=(ConstantEvaluation&&) = delete;

 private:
  SimContext& ctx_;
  bool before_;
};

}  // namespace delta
