#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/compilation_unit_set.h"
#include "elaborator/const_eval.h"
#include "elaborator/constant_xz_bits.h"
#include "elaborator/elab_messages.h"
#include "elaborator/elaborator_bind_scope.h"
#include "elaborator/elaborator_data.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_classes.h"
#include "elaborator/elaborator_validate_operations.h"
#include "elaborator/implicit_port_target.h"
#include "elaborator/net_data_type.h"
#include "elaborator/net_drivers.h"
#include "elaborator/pending_generate.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

class Arena;
class ClassPropertyDriverNames;
class DiagEngine;
struct AppliedTypeParams;
struct ConstFuncHome;
struct ContTargetLeaf;
struct DeclPatternTypes;
struct Expr;
struct InstanceScope;
struct NettypeResolutionTarget;
struct PatternSite;
struct SubroutineNameScope;
struct RealTyped;
struct RealUseScope;
struct TypeParamAssignments;
struct WildcardClaimSearch;

struct NameAhead {
  std::size_t depth = 0;
  bool in_a_procedure = false;
};

struct InstanceParamAssignments;

class Elaborator : public ElaboratorClassRules {
 public:
  struct ParamOverride {
    std::string_view name;
    int64_t value = 0;
    const Expr* value_expr = nullptr;
    std::optional<double> real{};
    bool unfolded = false;
    const AssignedType* assigned_type = nullptr;
  };

  using ParamList = std::vector<ParamOverride>;

  Elaborator(Arena& arena, DiagEngine& diag, CompilationUnit* unit);
  Elaborator(Arena& arena, DiagEngine& diag,
             const std::vector<CompilationUnit*>& units);

  RtlirDesign* Elaborate(std::string_view top_module_name);

  RtlirDesign* Elaborate(const std::vector<std::string_view>& top_names);

  RtlirDesign* Elaborate(const ConfigDecl* cfg);

  void SetLibraryDeclarationOrder(std::vector<std::string> order);

  void SetMaxGenerateIterations(int64_t max_iterations);

  void SetMaxInstanceDepth(int64_t max_depth);

 private:
  friend struct ItemElaborationStateSaver;
  friend struct UnitScopeTables;

  void RunPreElaborationValidations();

  RtlirDesign* ElaborateTops(const std::vector<ModuleDecl*>& top_decls);
  void LearnFinalParamValues(const std::vector<ModuleDecl*>& top_decls);
  RtlirDesign* ElaborateTopsOnce(const std::vector<ModuleDecl*>& top_decls);
  void ElaborateTopModules(const std::vector<ModuleDecl*>& top_decls,
                           RtlirDesign* design);
  void ResolveDefparamsAndGenerates(RtlirDesign* design);

  void ValidateNameSpaces();

  void ValidateConfigs();

  void ValidateConfigDesignStatements();

  void ValidateConfigDefaultClauses();

  void ValidateConfigInstanceClauses();

  void ValidateConfigCellClauses();

  void ValidateConfigPackageBinding();

  void ValidateConfigHierarchicalRules();

  void ValidateConfigLocalparams();

  void ValidateConfigParamOverrides();

  void CollectConfigInstanceParamOverrides(const ConfigDecl* cfg);
  void CollectConfigCellClauseOverrides(const ConfigDecl* cfg);
  void CollectConfigInstanceBindOverrides(const ConfigDecl* cfg);
  void CollectConfigRuleTables(const ConfigDecl* cfg);
  void CollectCellUseOverride(const ConfigDecl* cfg, const ConfigRule* rule);
  const ConfigDecl* DelegatedConfigFor(std::string_view cell) const;
  void EnterDelegatedConfig(const ConfigDecl* inner);
  void LeaveDelegatedConfig();

  void ValidateAnonymousProgramNameSharing();

  void ValidateAnonymousProgramHierRefs();

  void ValidatePackageItems();
  void ValidateScopePatterns();
  void CheckScopeBodyPatterns(const PatternSite& site,
                              const ScopeMap& constants,
                              const DeclPatternTypes& types);
  void CheckGeneratedPatterns(const std::vector<ModuleItem*>& items,
                              RtlirModule* mod);

  void ValidatePackageReferences();

  void ValidatePackageExports();

  void ValidatePackageImportRules(const ModuleDecl* decl);
  void WalkImportRules(const ModuleDecl* decl, DiagEngine& diag,
                       WildcardClaimSearch* search);
  std::optional<std::size_t> DepthClaimingFromAWildcard(
      const ModuleDecl& decl, std::string_view name, const ModuleItem* reader);
  std::optional<NameAhead> NearestNameAhead(const ModuleDecl& decl,
                                            std::string_view name,
                                            const ModuleItem* reader);

  void ValidateHierRefToImportedName(const ModuleDecl* decl,
                                     const RtlirModule* mod);

  void ApplyCompilationUnitImports(const ModuleDecl* decl, RtlirModule* mod);
  void ApplyHeaderImports(const ModuleDecl* decl, RtlirModule* mod);
  void ApplyEntryImports(const ModuleDecl* decl, RtlirModule* mod);
  void ApplyBodyImport(const ImportItem& import_item);
  void RecordBlockImport(const ImportItem& import_item, std::string_view step,
                         RtlirModule* mod);
  void ApplyImportHere(const ImportItem& import_item);
  std::unordered_set<std::string_view> TypesDeclaredHere() const;

  void ValidatePortAndModportDeclarations();

  void ValidateSpecifyBlocks();

  void RegisterCuScopeItems();
  void RegisterUnitScopeNames();

  void ResolveExternModules();

  ModuleDecl* FindModule(std::string_view name) const;
  ModuleDecl* SearchModule(std::string_view name) const;
  ModuleDecl* FindDesignCell(std::string_view library,
                             std::string_view cell) const;

  std::optional<ModuleDecl*> ResolveCellUseOverride(
      std::string_view name, const ModuleDecl* found) const;

  std::optional<ModuleDecl*> ResolveInstanceBindOverride() const;

  ModuleDecl* FindNestedDecl(std::string_view name) const;
  ModuleDecl* FindModuleInScope(std::string_view name) const;
  ModuleDecl* FindInstanceCell(std::string_view name) const;
  const ModuleDecl* InterfaceNamed(std::string_view name) const;
  const ModuleDecl* InterfaceOfPort(const PortDecl& port) const;
  bool NamesVisibleType(std::string_view name) const;
  void ReportDirectionsOfInterfacePorts(const ModuleDecl& decl);

  void ReportUndeclaredTypeName(const ModuleItem* item);
  RtlirModule* ElaborateModule(const ModuleDecl* decl, const ParamList& params);
  void TakePendingCheckerActuals(const ModuleDecl* decl, RtlirModule* mod);
  void EnterModulePath(const ModuleDecl* decl, RtlirModule* mod,
                       const std::vector<const void*>& bodies);
  void LeaveModuleRecordingTypeParams(RtlirModule* mod);
  bool FoldMayDifferByPlace() const;
  const void* FoldedTypeRefOwner() const;
  bool AdoptExpressionTypeRef(DataType& dt, const Expr* ref,
                              const RtlirModule* mod);
  bool AdoptFoldedTypeRef(DataType& dt, const Expr* ref,
                          const std::optional<DataType>& type,
                          const RtlirModule* mod);
  void RecordFoldedTypeRef(std::string_view name, const DataType& type,
                           const RtlirModule* mod);
  void RefreshFoldedTypeRef(std::string_view name, const RtlirModule* mod);
  void EnterFoldedTypeRefOwner(const void* owner);
  void LeaveFoldedTypeRefOwner(const void* owner, const RtlirModule* mod);
  void LeaveGenerateBodyTypeRefs(const std::vector<ModuleItem*>& items,
                                 RtlirModule* mod);
  void MovePlaceTypeFactsInto(RtlirModule* mod);
  void RecordTypeFacts(std::string_view name, const DataType& type,
                       const ScopeMap* scope, std::string_view step,
                       const RtlirModule* mod);
  std::string_view EnterTypeStep(std::string_view name);
  void RecordBlockTypeFacts(std::string_view name, const RtlirModule* mod);

  void ElaborateParamPortList(const ModuleDecl* decl,
                              const InstanceParamAssignments& assigns,
                              RtlirModule* mod);
  void ElaborateParamPortListInScope(const ModuleDecl* decl,
                                     const InstanceParamAssignments& assigns,
                                     RtlirModule* mod);

  void ElaboratePorts(const ModuleDecl* decl, RtlirModule* mod);
  void TypePortsByTheirExpressions(RtlirModule& mod);
  void SettleExpressionPorts(const ModuleDecl& decl, RtlirModule& mod);
  void RetypeExpressionPorts(RtlirModule& mod, const TypeShapeTables& own);

  void ElaborateItem(ModuleItem* item, RtlirModule* mod);
  bool ElaborateDeclItem(ModuleItem* item, RtlirModule* mod);
  void ElaborateModuleClassDecl(ModuleItem* item, RtlirModule* mod);
  bool ElaborateBehavioralItem(ModuleItem* item, RtlirModule* mod);
  void AddProcedure(ModuleItem* item, RtlirModule* mod, RtlirProcessKind kind);
  void ReportProcedureParamTypes(const ModuleItem* item, const RtlirModule* mod,
                                 const ScopeMap& scope);
  void ReportSpecializationErrors(const DataType& written, SourceLoc loc,
                                  const RtlirModule* mod);
  void ReportStaticConstReadingVariable(const ModuleItem* item,
                                        const RtlirModule* mod);
  bool NamesVariableNetOrPort(std::string_view name,
                              const ScopeMap& constants) const;
  void JudgeOpenBoundsIn(const std::vector<ModuleItem*>& items,
                         const RtlirModule& mod);
  bool IsConstantFunction(const ModuleItem* func, const ScopeMap& constants);
  void AddInferenceCallees(const Stmt* body, RtlirModule* mod);
  std::vector<const std::vector<ModuleItem*>*> GenerateBodies() const;
  std::string_view ImportOriginAmong(const std::vector<ModuleItem*>& items,
                                     std::string_view name);
  bool BlockSuppliesName(std::size_t depth, std::string_view name);
  std::size_t NearestSupplier(std::size_t outermost, std::string_view name);
  std::optional<std::string> PrefixDeclaring(std::size_t depth,
                                             std::string_view name);
  void ResolveStaticAssertionClock(ModuleItem* item,
                                   const std::vector<EventExpr>& default_clock);
  bool ElaborateAssertionItem(ModuleItem* item, RtlirModule* mod);

  void ElaborateSequenceDeclItem(ModuleItem* item, RtlirModule* mod);
  void ElaboratePropertyDeclItem(ModuleItem* item, RtlirModule* mod);
  void CheckPropertyOperandInstances(const ModuleItem* item);
  void ElaborateAssertPropertyItem(ModuleItem* item, RtlirModule* mod);
  void ElaborateParamDecl(ModuleItem* item, RtlirModule* mod);
  void ElaborateTypeParamBody(ModuleItem* item,
                              const AssignedType& default_type,
                              RtlirParamDecl& pd, RtlirModule* mod);
  void ElaborateValueParamBody(ModuleItem* item, RtlirParamDecl& pd,
                               RtlirModule* mod, const ScopeMap& scope);
  void ResolveBodyTypeParam(const ModuleItem* item,
                            const AssignedType& default_type,
                            RtlirParamDecl& pd, RtlirModule* mod);
  AssignedType TypeAssignedIn(const RtlirModule* mod, const Expr* value,
                              SourceLoc loc);
  void ReadTypesAssigned(ParamList& params, const ModuleDecl& child_decl,
                         const RtlirModule* mod);
  AppliedTypeParams ApplyTypeParams(TypeParamAssignments from,
                                    const ModuleDecl* child_decl,
                                    const RtlirModule* mod);
  void BindTypeParamDims(std::string_view name, const std::vector<Expr*>& dims);
  const UnpackedArrayType* TypeBoundTo(const RtlirParamDecl& param) const;
  void BindTypeParamPort(const ModuleDecl& decl, std::size_t i,
                         const AssignedTypes& assigned, RtlirParamDecl& param,
                         RtlirModule* mod);
  AssignedType BodyTypeParamDefault(ModuleItem* item, RtlirModule* mod);
  bool NamesNoType(const DataType& type, const RtlirModule* mod) const;
  void ElaborateNetDecl(ModuleItem* item, RtlirModule* mod);
  void RecordNetDeclNames(const ModuleItem* item);
  bool ElaborateUserNettypeNet(ModuleItem* item, RtlirModule* mod);
  void ElaborateUnitNettypeNet(ModuleItem* item);
  void RegisterUnitAndPackageNettypeNets();
  std::string_view UnresolvedNettypeOf(const DataType& type) const;

  void ElaborateVarDecl(ModuleItem* item, RtlirModule* mod);
  void ResolveVarDeclTypeRefs(ModuleItem* item, RtlirModule* mod);
  ModuleItem* DeclarationOfInstance(ModuleItem* item, const RtlirModule& mod);
  ModuleItem* TypedDeclaration(ModuleItem* item, RtlirModule* mod);
  ModuleItem* ResolveArgumentTypeRefs(ModuleItem* item, RtlirModule* mod);
  DataType ArgumentTypedef(const DataType& element, std::vector<Expr*> dims,
                           SourceLoc loc, RtlirModule* mod);
  void CarryOperandDims(std::vector<DataType>& args, SourceLoc loc,
                        RtlirModule* mod);
  void CarryTakenOperandDims(DataType& type, SourceLoc loc, RtlirModule* mod);
  void CarryLocalOperandDims(Stmt* s, RtlirModule* mod);
  void CarryClassOperandDims(ClassDecl& cls, RtlirModule* mod);
  bool ReconcilePartialPort(const ModuleItem& item, bool decl_signed,
                            NetType net_type, RtlirModule* mod);
  void SetVariableTypeInfo(const ModuleItem* item, RtlirVariable& var,
                           const ScopeMap& scope);
  void NameAdoptedArrayTypedef(const ModuleItem* item,
                               std::string_view typedef_name,
                               RtlirVariable& var);
  RtlirVariable VariableDeclaredBy(ModuleItem* item,
                                   std::string_view adopted_array_typedef,
                                   RtlirModule* mod);
  void DeclareVariableSizePort(const PortDecl& port, RtlirModule* mod);
  void ElaborateContAssign(ModuleItem* item, RtlirModule* mod);
  void ValidateGeneratedItem(const ModuleItem* item, RtlirModule& mod);
  void RecordProcTarget(std::string_view name, SourceLoc loc);
  void ReportForcesOverMixture(std::string_view declared,
                               std::string_view name);
  void ValidateSubroutineBodyTargets(const ModuleItem* item,
                                     const RtlirModule& mod,
                                     const ScopeMap& scope);
  void ResolvePackedStructParam(RtlirParamDecl& pd, const DataType* type,
                                const Expr* default_value,
                                const ScopeMap& scope);
  void ReportProceduralNetTargets(
      const std::unordered_map<std::string_view, SourceLoc>& targets);
  void RecordGateOutputDrivers(const ModuleItem* item);
  bool ValidateContAssignLeaves(ModuleItem* item, RtlirModule* mod,
                                const std::vector<ContTargetLeaf>& leaves);
  bool ValidateContAssignLeaf(ModuleItem* item, RtlirModule* mod,
                              const ContTargetLeaf& leaf,
                              const ScopeMap& scope);
  void ValidateContAssignVarLeaf(ModuleItem* item, std::string_view name);
  void ValidateContAssignIdentLhs(std::string_view name, ModuleItem* item,
                                  RtlirModule* mod);
  void ValidateContAssignDriveStrength(ModuleItem* item, RtlirModule* mod);
  void ElaborateSpecparam(ModuleItem* item, RtlirModule* mod);

  void TakeFirstNamesType(const ModuleItem& second_name, RtlirModule* mod);

  void ElaborateTypedef(ModuleItem* item, RtlirModule* mod);
  void ResolveInterfacePortTypedef(ModuleItem* item, RtlirModule* mod);
  void ResolveClassInterfaceTypedefs(const ClassDecl& cls, RtlirModule* mod);
  bool IsDataPort(const PortDecl& port) const;
  const std::unordered_map<std::string_view, std::string_view>&
  CurrentGenericPortInterfaces() const;
  void ValidateTypedefShape(const DataType& dtype, SourceLoc loc,
                            const ScopeMap* member_default_scope);
  void ValidateCuTypedefs();

  void ElaborateNettypeDecl(ModuleItem* item, RtlirModule* mod);
  void RegisterNettypeResolutionAndCanonical(const ModuleItem* item);
  void CheckNettypeResolutionFunction(const ModuleItem* item,
                                      const SubroutineNameScope& where,
                                      const ScopeMap& constants);
  void CheckUnitAndPackageNettypeResolutions();
  std::string_view HomePackageOf(const ModuleItem* item) const;
  DataType InHomePackage(const DataType& type, std::string_view home) const;
  bool ResolutionTypesMatch(const UnpackedArrayType& nettype,
                            const UnpackedArrayType& written,
                            const ScopeMap& constants) const;
  UnpackedArrayType FunctionSideType(
      const DataType& written, std::vector<Expr*> dims,
      const NettypeResolutionTarget& target) const;
  NettypeResolutionSig ResolutionSignature(
      const ModuleItem& item, const NettypeResolutionTarget& target,
      const ScopeMap& constants) const;

  void ElaborateItems(const ModuleDecl* decl, RtlirModule* mod);
  void ElaborateItemsInOrder(const ModuleDecl* decl, RtlirModule* mod);

  void InstantiateImplicitNestedModules(
      const ModuleDecl* decl,
      const std::vector<std::pair<std::string_view, ModuleDecl*>>& nested,
      RtlirModule* mod);
  void InstantiateUnlessInstantiated(const ModuleDecl* nested,
                                     RtlirModule* mod);
  void MakeImplicitInstance(const ModuleDecl* nested, RtlirModule* mod);
  void ResetItemElaborationState();
  void RunPostItemValidations(const ModuleDecl* decl, RtlirModule* mod);

  bool IsUnconditionalSince(std::size_t level) const;
  bool InstantiatesWithoutEnd(const ModuleItem* item, const ModuleDecl* child);
  void ElaborateModuleInst(ModuleItem* item, RtlirModule* mod);
  void CheckCheckerArguments(const ModuleItem* item, const ModuleDecl* checker,
                             RtlirModule* mod);
  void RecordInstanceNettypeDrivers(const RtlirModuleInst& inst,
                                    const ModuleItem* item,
                                    const ModuleDecl* child_decl,
                                    RtlirModule* mod);
  void ElaborateChildInstance(RtlirModuleInst& inst, const ModuleItem* item,
                              ModuleDecl* child_decl, RtlirModule* mod,
                              const ScopeMap& parent_scope);
  void CheckInstancePorts(RtlirModuleInst& inst, const ModuleItem* item,
                          RtlirModule* mod);
  void ConnectBoundInstance(RtlirModuleInst& inst, const ModuleDecl* child_decl,
                            RtlirModule* target);
  void ConnectInstance(RtlirModuleInst& inst, const ModuleItem* item,
                       const ModuleDecl* child_decl, RtlirModule* mod);
  void CheckInstanceConnections(RtlirModuleInst& inst, const ModuleItem* item,
                                RtlirModule* mod,
                                const std::vector<uint32_t>& inst_dim_sizes,
                                uint32_t total_instances);

  void CheckPrimitiveTerminals(const ModuleItem* item, RtlirModule* mod);

  void ElaborateUdpInst(ModuleItem* item, RtlirModule* mod);

  void ElaborateOneUdpInst(const ModuleItem* item, RtlirModule* mod,
                           std::optional<int64_t> index);

  UdpDecl* FindUdpByName(std::string_view name) const;
  UdpDecl* FindUdpForInstance(const ModuleItem* item);

  std::optional<UdpDecl*> ResolveUdpUseOverride(std::string_view name) const;

  void ReclassifyForwardUdpInstances(const ModuleDecl* decl);

  Expr* MakePullExpr(NetType drive);
  Expr* MakeHighZExpr();

  void BindPorts(RtlirModuleInst& inst, const ModuleItem* item,
                 RtlirModule* parent_mod, const ModuleDecl* child_decl);

  bool BindExplicitPort(const PortBindScope& scope, size_t index);
  void PrepareExplicitConnNet(const PortBindScope& scope,
                              const ExplicitPortBind& bind);
  bool ResolveExplicitTarget(const PortBindScope& scope, size_t index,
                             ExplicitPortBind& bind);
  void CheckExplicitConnLegality(const PortBindScope& scope,
                                 const ExplicitPortBind& bind);
  void RecordOutputPortDrivenVariables(const Expr* conn_expr, SourceLoc loc);
  void RecordOutputPortVariable(std::string_view name, SourceLoc loc);
  void SynthesizeExplicitDefault(const PortBindScope& scope,
                                 ExplicitPortBind& bind);
  void CheckPortModportConsistency(const PortBindScope& scope,
                                   const RtlirPortBinding& binding,
                                   const Expr* conn_expr,
                                   const RtlirPort* child_port);
  void BindWildcardPorts(const PortBindScope& scope);
  bool MeetsNoSignal(const PortBindScope& scope, std::string_view name,
                     const ImplicitPortTarget& target);

  void BindPortByItsName(const PortBindScope& scope, const RtlirPort& port,
                         RtlirPortBinding& binding);

  void BindOneWildcardPort(const PortBindScope& scope, const RtlirPort& port);
  ImplicitPortTarget TargetSeen(const PortBindScope& scope,
                                std::string_view name, ImportsSeen imports);
  ImplicitPortTarget TargetNamed(const PortBindScope& scope,
                                 std::string_view name, bool is_wildcard);
  void SettleNamesOfABind(const PortBindScope& scope,
                          const ExplicitPortBind& bind);
  bool IsInReachOfTheTarget(const PortBindScope& scope, std::string_view name);
  void NameTarget(Expr* name, const ImplicitPortTarget& target);
  void BindWildcardDeclaredPort(const PortBindScope& scope,
                                const RtlirPort& port,
                                const ImplicitPortTarget& target,
                                RtlirPortBinding& binding);
  void BindTrailingInputPorts(const PortBindScope& scope);

  void CheckPortCoercion(const RtlirModuleInst& inst, SourceLoc loc);

  void CheckUwirePortMerge(RtlirModuleInst& inst, const ModuleItem* item,
                           RtlirModule* parent_mod);

  struct InstanceDrivers {
    const RtlirModuleInst& inst;
    const NetDrivers& inside;
    uint32_t instances;
  };

  NetNaming NamingIn(const RtlirModule& mod) const;
  bool DrivesOutward(const RtlirModuleInst& inst,
                     const RtlirPortBinding& binding);
  void DriveNetsThroughPort(const RtlirPortBinding& binding,
                            const InstanceDrivers& from, RtlirModule& mod);

  void CheckInterconnectPortMerge(const RtlirModuleInst& inst,
                                  const ModuleItem* item,
                                  RtlirModule* parent_mod);

  void ResolveInterconnectPrimitiveTerminals(
      const std::vector<Expr*>& terminals, RtlirModule* mod);

  void ValidateUnpackedArrayPorts(const RtlirModuleInst& inst,
                                  const ModuleItem* item,
                                  RtlirModule* parent_mod);
  void ValidateInstanceArrayPorts(const RtlirModuleInst& inst,
                                  const ModuleItem* item,
                                  RtlirModule* parent_mod,
                                  const std::vector<uint32_t>& inst_dim_sizes,
                                  uint32_t total_instances);

  ScopeMap BuildConstantScope(RtlirModule* mod) const;
  ScopeMap BuildConstantScope(RtlirModule* mod,
                              const GenBlockPrefixes& scopes) const;

  bool RefersToUnboundedParam(const RtlirModule* mod,
                              std::string_view name) const;

  Expr* DollarPassedBy(const Expr* value, const RtlirModule* mod);

  void PassDollarArguments(ParamList& child_params, const RtlirModule* mod);

  bool NamesADataType(const Expr* value, const RtlirModule* mod) const;

  bool ScopedReadIsParameter(const Expr* access) const;

  void AddScopedParameterReads(const Expr* e, ScopeMap& constants) const;

  bool CallsAFunctionNotConstantHere(const Expr* e, const ScopeMap& constants);

  void ReportOverrideOperands(const ParamList& child_params,
                              const ModuleDecl& child_decl,
                              const RtlirModule* mod,
                              const ScopeMap& parent_scope);

  void PassConfigDollarArguments(
      std::vector<std::pair<std::string_view, Expr*>>& params);

  bool ContainsDollarSubexpr(const Expr* e) const;

  void ElaborateGenerateIf(ModuleItem* item, RtlirModule* mod,
                           const ScopeMap& scope);

  void ElaborateGenerateCase(ModuleItem* item, RtlirModule* mod,
                             const ScopeMap& scope);

  struct ConditionalGenerateBlock {
    std::string_view name;
    bool name_is_generated = false;
    const std::vector<ModuleItem*>& body;
    bool has_begin_end = false;
  };

  void ElaborateConditionalGenerateBlock(const ConditionalGenerateBlock& block,
                                         RtlirModule* mod);

  struct GenerateForOpening {
    std::string_view genvar_name;
    int64_t init_value;
  };

  std::optional<GenerateForOpening> OpenGenerateForLoop(ModuleItem* item,
                                                        RtlirModule* mod,
                                                        const ScopeMap& scope);

  void ElaborateGenerateFor(ModuleItem* item, RtlirModule* mod,
                            const ScopeMap& scope);

  void ElaborateGenerateBlockItem(ModuleItem* item, RtlirModule* mod);

  void ElaborateGenerateBlockImport(ModuleItem* item, RtlirModule* mod);
  std::string_view EnterImportStep(const ImportItem& import_item,
                                   RtlirModule* mod);

  void ElaborateGenerateItems(const std::vector<ModuleItem*>& items,
                              RtlirModule* mod);
  void CloseGenerateBody(const std::vector<ModuleItem*>& items,
                         RtlirModule* mod);
  void ElaborateGenerateBlockBody(const std::vector<ModuleItem*>& items,
                                  RtlirModule* mod);
  void RecordNearerAssertionNames(
      const std::vector<ModuleItem*>& items,
      const std::unordered_set<std::string_view>& others);
  void RecordModulesAssertionNames(const ModuleDecl& decl);

  void AssignGenerateBlockNames(const ModuleDecl* decl);

  void CheckGenerateConstructs(const ModuleDecl* decl);

  std::vector<DefparamSite> CollectDefparamSites(RtlirModule* mod,
                                                 const ModuleDecl* decl) const;

  void ApplyDefparams(RtlirModule* mod, const ModuleDecl* decl);

  void ApplyDefparamSite(RtlirModule* mod, const DefparamSite& site,
                         const ScopeMap& scope);

  void ApplyDefparamsRecursively(RtlirModule* mod);

  struct DefparamTopRooted {
    RtlirModule* root;
    HierPath steps;
    RtlirModule* target_mod;
  };
  RtlirParamDecl* ResolveDefparamFromTop(const HierPath& path,
                                         DefparamTopRooted& rooted);

  void WarnUnresolvedDefparams(RtlirModule* mod);
  void ReportUnresolvedDefparams(RtlirModule* mod, const ModuleDecl* decl);

  void ReportUnresolvedDefparamSite(RtlirModule* mod, const DefparamSite& site,
                                    const ScopeMap& mod_scope);
  const RtlirParamDecl* ParamAtPathFromAnyRoot(RtlirModule* mod,
                                               const HierPath& path);
  const RtlirParamDecl* ParamOfWhichPathNamesAPart(RtlirModule* mod,
                                                   const HierPath& path);
  bool ReportUnappliedDefparamPath(RtlirModule* mod, SourceLoc loc,
                                   const HierPath& path,
                                   const HierPath& writer);

  void CheckEarlyResolutionAmbiguity(
      RtlirModule* mod, const std::unordered_set<std::string_view>& top_names);
  void CheckEarlyResolutionAmbiguities(const RtlirDesign* design);

  void QueuePending(ModuleItem* item, RtlirModule* mod);
  void ProcessPendingGenerate(const PendingGenerate& pg);
  void ProcessPendingBatch();

  RtlirParamDecl* ResolveDefparamSteps(RtlirModule* root, const HierPath& path,
                                       const HierPath& writer,
                                       RtlirModule** out_mod = nullptr);

  void RecomputeDependentParams(RtlirModule* mod);
  void RefoldChildOverrides(RtlirModule* mod, const ScopeMap& mod_scope);
  bool MaybeCreateImplicitNet(std::string_view name, SourceLoc loc,
                              RtlirModule* mod);
  bool CreateImplicitNet(std::string_view name, SourceLoc loc,
                         RtlirModule* mod);
  bool DeclaresNetOrVariable(std::string_view name) const;
  bool NamesNet(std::string_view name, SourceLoc loc) const;
  bool RootNamesNet(std::string_view root, SourceLoc loc) const;
  std::unordered_set<std::string_view> NetNamesAt(SourceLoc loc) const;
  void DeclareInModuleNameSpace(std::string_view name, SourceLoc loc);

  std::string_view ScopedName(std::string_view base);
  std::string_view InternedGenPrefix();
  void ResolveTypeRef(DataType& dt, SourceLoc loc, const RtlirModule* mod);

  void ValidateArrayInitPattern(const ModuleItem* item, const RtlirModule* mod);

  void ValidateModuleConstraints(const ModuleDecl* decl, RtlirModule* mod);
  void RunUnsizedConcatWalks(const RtlirDesign& design);

  void ValidateTimescaleConsistency();

  void ValidateTimescaleOrder();

  void ValidateEnumDecl(const DataType& dtype, SourceLoc loc,
                        bool declares_its_constants);

  void ValidateVirtualInterfaceContAssign(const ModuleItem* item);

  void ValidateVirtualInterfaceSensitivity(const ModuleItem* item);
  void ReportVirtualInterfaceInInferredSensitivity(const ModuleItem* item);

  void ValidateVirtualInterfaceOps(const ModuleDecl* decl);

  void WalkStmtsForVirtualInterfaceOps(const Stmt* s);

  void ValidateEventOps(const ModuleDecl* decl);

  void ValidateGetpatternUses(const ModuleDecl* decl);
  void ValidateGetpatternContAssign(const ModuleItem* item,
                                    const RtlirModule* mod);
  bool NamesMemoryElement(const Expr* arg) const;

  void WalkStmtsForEventOps(const Stmt* s);

  void ValidateVirtualInterfaceClocking(const ModuleDecl* decl);

  void ValidateInterfaceObjectAccess(const ModuleDecl* decl);
  void ValidateGenericPortModportAccess(const ModuleDecl* child,
                                        const RtlirModuleInst& inst);

  void ValidateUnpackedDimRange(const std::vector<Expr*>& dims, SourceLoc loc,
                                const RtlirModule* mod);

  NamesXzConstant ModuleNamesXz(const RtlirModule& mod) const;

  void ValidatePackedDimOnPredefinedType(const DataType& dtype, SourceLoc loc);

  void ValidatePackedDimOnDisallowedType(const DataType& dtype, SourceLoc loc);

  void ValidateArrayAssignments(const ModuleDecl* decl);
  void ValidateArrayAssignmentsInUnitScopes();

  void ValidateAssocArraySlices(const ModuleDecl* decl);

  void ValidateAssocWildcardTraversal(const ModuleDecl* decl);

  void ValidateAssocIndexSelect(const ModuleDecl* decl);
  void ValidateAssocIndexSelectInUnitScopes();

  void TrackVarArrayInfo(
      const ModuleItem* item, RtlirVariable& var, const ScopeMap& scope,
      std::unordered_map<std::string_view, VarArrayInfo>& out);
  void RecordNetEnumeration(const ModuleItem& item, RtlirModule& mod,
                            RtlirNet& net);
  void RecordNetArrayShape(ModuleItem* item, const RtlirNet& net,
                           RtlirModule* mod);

  void ValidateVarDeclTypes(ModuleItem* item, const ScopeMap& scope,
                            bool writes_its_type);

  bool ValidateEnumLiteral(const EnumMember& member, uint32_t base_width,
                           bool is_2state);

  void ValidateRealUses(const ModuleItem* item, const RtlirModule& mod);
  RealTyped OwnRealTyped(std::string_view name,
                         const RealUseScope& scope) const;
  RealTyped ModuleRealTyped(std::string_view name,
                            const RealUseScope& scope) const;
  void ValidateItemConstraints(const ModuleItem* item, const RtlirModule& mod,
                               const ScopeMap& scope);
  void ValidateItemRules(const ModuleItem* item, const RtlirModule& mod,
                         const ScopeMap& scope);

  void ValidateDeferredAssertionActions(const ModuleDecl* decl);
  void WalkStmtsForDeferredActions(
      const Stmt* s, const std::unordered_set<std::string_view>& auto_vars);

  void ValidateChandleContAssign(const ModuleItem* item);

  void ValidateChandleOps(const ModuleDecl* decl);
  void WalkStmtsForChandleOps(const Stmt* s);

  void ValidateInterconnectContAssign(const ModuleItem* item);

  void ValidateMixedAssignments();
  void ReportOutputPortMixtures(std::string_view declared,
                                std::string_view name);

  void ValidateInputPortAssignments(const ModuleDecl* decl);

  void ValidatePatterns(const ModuleDecl* decl);

  void ValidateProceduralNetAssign();
  void ValidateDynamicElementsWrittenInBodies(const ModuleDecl* decl);
  void ValidateDynamicElementsOutsideProcedures(const ModuleDecl* decl);
  void AdoptProceduralTypedefDims(const ModuleDecl* decl);
  void AdoptProceduralTypedefDimsIn(const std::vector<ModuleItem*>& items);
  void AdoptUnitTypedefDims();
  void ValidateArrayQueryOnDynamicType(const ModuleDecl* decl);
  void ValidateArrayQueryOnVariableDim(const ModuleDecl* decl);
  void ValidateRandomSeedType(const ModuleDecl* decl);
  void ValidatePlaOutputTerms(const ModuleDecl* decl);
  void ValidateStringOutputTaskTargets(const ModuleDecl* decl);
  void ValidatePlaAscendingOrder(const ModuleDecl* decl);
  void ValidateBitsCallRestrictions(const ModuleDecl* decl);
  void ValidateBitVectorFunctionArgs(const ModuleDecl* decl);

  void ValidatePartSelectBounds(const ModuleDecl* decl);

  void ValidateElabSystemTask(const ModuleItem* item, RtlirModule* mod);
  void RecordConstFuncSeverity(const ConstFuncSeverityCall& call);
  void FindEnumerations(std::vector<ElabTaskArg>& args, const RtlirModule* mod,
                        const ScopeMap& constants) const;
  std::vector<ElabTaskArg> FoldConstFuncTaskArgs(
      const ConstFuncSeverityCall& call, const ConstFuncHome& home);
  void RecordElabMessage(const RtlirModule* holder, ElabMessage message);
  void RefoldElabMessages(RtlirModule* mod);
  void PrintElabMessages(RtlirDesign& design);

  void ElaborateLetFormals(ModuleItem* item, const RtlirModule* mod);

  void ValidateDpiImport(const ModuleItem* item);

  void ValidateDpiDeclarations();

  void ValidateDpiGlobalNameSpace();

  void ValidateTypenameAsElabConstant(const Expr* init);

  void ValidateAlias(const ModuleItem* item, RtlirModule* mod);

  void ValidateSpecparamInParams(const ModuleDecl* decl);

  void ValidateHierRefInDeclRange(const ModuleDecl* decl);

  void ValidateValueParams(const ModuleDecl* decl, const RtlirModule* mod);

  void ValidateLhsPatternWidths(const ModuleDecl* decl, const RtlirModule* mod);
  void ValidateItemLhsPatternWidths(const ModuleItem* item,
                                    const RtlirModule* mod);
  void CheckLhsPattern(const Expr* lhs, const Expr* rhs,
                       const RtlirModule* mod);

  void ValidateSpecifyPathWidths(RtlirModule* mod);

  std::function<bool(const Expr& target)> BehindHandleIn(
      const RtlirModule& mod) const;

  ClassPropertyDriverNames NamesWith(const ScopeMap& scope,
                                     const ExprTypeScope& types);

  void WithNamesOfWritten(
      const RtlirModule& mod, const ScopeMap& scope,
      const std::function<void(ClassPropertyDriverNames&)>& use);

  const std::vector<Writer>& RecordWriters(
      const std::vector<const ModuleItem*>& items, const RtlirModule& mod,
      const ScopeMap& scope, ClassPropertyDriverNames& names);

  void RecordWritersAmong(const std::vector<const ModuleItem*>& items,
                          RtlirModule* mod);

  void RecordWritersOfModule(const ModuleDecl* decl, RtlirModule* mod);

  const std::vector<Writer>& WritersOfOuter(const ModuleItem& subroutine);

  std::vector<Writer> WritersOfOuterSubroutines();

  void JudgeWritersOf(const RtlirDesign& design);

  void ValidateDisableTargets(const ModuleDecl* decl);

  void ValidateFinalTaskEnables(const ModuleDecl* decl);

  void ValidateFunctionBody(const ModuleItem* item,
                            const SubroutineNameScope& where,
                            bool is_class_method = false);
  SubroutineNameScope ModuleSubroutineNameScope() const;
  std::vector<InstanceScope> InstancePath() const;

  void ValidateFunctionArgDefaultsScope(const ModuleItem* item);

  void ValidateAutomaticVarProcWrites(const ModuleDecl* decl);
  void ValidatePathsToLocalVariables(const ModuleDecl* decl);

  void ValidateJumpStatements(const ModuleDecl* decl);

  void ValidateForeachLoops(const ModuleDecl* decl);

  void ValidateRandsequenceProductionNames(const ModuleDecl* decl);

  void CheckJumpStatementsIn(const std::vector<ModuleItem*>& items);
  void CheckForeachLoopsIn(const std::vector<ModuleItem*>& items);
  void CheckForeachLoopsInClass(const ClassDecl* cls);
  void CheckPatternsIn(const std::vector<ModuleItem*>& items);
  void CheckPatternsInClass(const ClassDecl* cls);
  void CheckRealUsesIn(const std::vector<ModuleItem*>& items);
  void CheckRealUsesInClass(const ClassDecl* cls);
  void ElaborateScopeLetFormals(const std::vector<ModuleItem*>& items);
  void ValidatePerDeclarationRulesInScopeItems(
      const std::vector<ModuleItem*>& items);
  void ValidatePerDeclarationRulesInUnitClass(const ClassDecl* cls);
  void CheckRandsequenceNamesIn(const std::vector<ModuleItem*>& items);

  void ValidatePerDeclarationRulesInUnitScopes();
  void CheckUnitScopeDeclaredTypes();

  void ValidateConstantFunctionCalls(const ModuleDecl* decl,
                                     const RtlirModule* mod);
  void ValidateTaskCallsInExpressions(const ModuleDecl* decl);
  std::unordered_set<std::string> ReachableTaskNames() const;
  void ValidateDpiOpenArrayArgs(const ModuleDecl* decl);
  void WalkStmtsForDpiArgs(const Stmt* s);
  void WalkExprForDpiCalls(const Expr* e);
  void CheckDpiOpenArrayCall(const Expr* call);

  void ValidateBackgroundFuncCallContext(const ModuleDecl* decl);

  void ValidateSubroutineCallArgs(const ModuleDecl* decl);
  void ValidateRefArgActuals(const ModuleDecl* decl);
  void ResetPendingElaboration();

  void ValidateScopeRandomizeCalls(const ModuleDecl* decl);

  void ValidateParameterizedMailboxCalls(const ModuleDecl* decl,
                                         const RtlirModule* mod);

  void ValidateArrayArgTypes(const ModuleDecl* decl);

  void TrackEnumVariable(const ModuleItem* item);
  void EmitBareEnumMembers(const ModuleItem* item, RtlirModule* mod);
  void DeclareTypeParamPortEnums(const ModuleDecl& decl, std::size_t i,
                                 const RtlirParamDecl& param,
                                 const ParamList& params, RtlirModule* mod);
  void DeclareTypeParamEnums(const DataType& written,
                             const RtlirParamDecl& param, bool overridden,
                             RtlirModule* mod);
  void EmitInPlaceEnumMembers(const DataType& type, std::string_view key,
                              SourceLoc loc, RtlirModule* mod);
  void DeclareOverrideEnumConstants(const ModuleItem& item, RtlirModule* mod);
  void DeclareOperandEnumConstants(const Expr& operand, std::string_view key,
                                   RtlirModule* mod);
  void EmitDeclarationEnumMembers(const ModuleItem* item, bool writes_its_type,
                                  RtlirModule* mod);
  void EmitStatementEnumMembers(const ModuleItem* item, RtlirModule* mod);
  void EmitArgumentEnumMembers(const DataType& type, std::string_view key,
                               SourceLoc loc, RtlirModule* mod);
  void ElaborateInstanceWithOverrideEnums(ModuleItem* item, RtlirModule* mod);

  void ValidateEnumAssignments(const ModuleDecl* decl);

  void WalkStmtsForEnumAssign(const Stmt* s);

  void ValidateConstAssignments(const ModuleDecl* decl);

  void ValidateUnitConstAssignments();

  void CheckEnumAssignStmt(const Stmt* s);

  void WalkExprForEnumCalls(const Expr* e);
  void CheckEnumCallArguments(const Expr* call);

  void ValidateClassMethodBodies(const ModuleDecl* decl);
  void ValidateClassMethods(const ClassDecl* cls, SubroutineNameScope where);
  void ValidateUnitAndPackageFunctionBodies();

  void DefaultPackageTaskFuncLifetimes();
  void ValidatePackageValueParams();

  void ValidateSequenceEventArgs(const ModuleDecl* decl, RtlirModule* mod);

  void CheckSequenceActuals(const std::vector<ModuleItem*>& items,
                            const RtlirModule& mod, const ScopeMap& constants);

  void ValidateClockingBlock(ModuleItem* item, RtlirModule* mod);

  void ValidateNoFormalShadowedByBodyLocal(ModuleItem* item);

  void ValidateRecursiveProperty(const ModuleItem* item);
  void ValidateRecursivePropertyArguments(const ModuleItem* item);

  void ValidateClockvarAccess(const ModuleDecl* decl);
  void ValidateCycleDelayDefaultClocking(const ModuleDecl* decl);
  void ValidateIntraAssignCycleDelay(const ModuleDecl* decl);
  void ValidateDuplicateDefaultClocking(const ModuleDecl* decl);
  void ValidateDefaultClockingReference(const ModuleDecl* decl);
  void ValidateDuplicateGlobalClocking(const ModuleDecl* decl);
  void ValidateDuplicateDefaultDisableIff(const ModuleDecl* decl);
  void ValidateGlobalClockReference(const ModuleDecl* decl);
  void ValidateGclkRequiresGlobalClocking(const ModuleDecl* decl);
  void ValidateFutureGclkPlacement(const ModuleDecl* decl);
  void ValidateContAssignToClockvar(const ModuleDecl* decl);
  void WalkStmtsForClockvarAccess(const Stmt* s);
  void CheckClockvarAccessExpr(const Expr* e, bool is_lvalue);
  void ValidateSyncDriveForm(const ModuleDecl* decl);
  void ValidateClockingSignalTargets(const ModuleDecl* decl);
  bool ExprTargetsWritableClockvar(const Expr* e) const;

  bool IsOutputClockvarSignal(std::string_view name) const;
  void ValidatePrimitiveDriveToClockvar(const ModuleDecl* decl);

  void ValidateScopeRules(const ModuleDecl* decl);

  void ValidateUnresolvedReferences(const ModuleDecl* decl,
                                    const RtlirModule* mod);
  bool IsDeclaredNameForRhs(std::string_view name) const;
  bool IsNameInModuleScope(std::string_view name) const;
  bool IsNameInEnclosingScope(std::string_view name) const;

  std::unordered_set<std::string_view> CaptureCurrentScopeNames() const;

  void ValidateHierRefIntoChecker(const ModuleDecl* decl);
  void ValidateFreeCheckerVariableAssignments(const ModuleDecl* decl);
  void ValidateCheckerVariableInitialAssignment(const ModuleDecl* decl);
  void ValidateHierRefInstanceArray(const ModuleDecl* decl, RtlirModule* mod);
  void CheckHierRefUndeclaredMember(
      const std::unordered_map<std::string_view, const RtlirModule*>& inst_type,
      const Expr* ma);
  void ValidateHierRefToAutomatic(const ModuleDecl* decl);
  void ValidateHierRefIntoProgram(const ModuleDecl* decl);

  void ValidateProgramSubroutineCall(const ModuleDecl* decl);

  void ValidateProgramWideSpaceAccess(const ModuleDecl* decl);

  void ValidateProgramWideSpaceAccessInPackageAndCuScopes();

  void ApplyBindDirectives(const std::vector<RtlirModule*>& tops);
  struct BindWalkCtx;
  void WalkForBind(RtlirModule* mod, const std::string& hier_path,
                   bool under_bind, BindWalkCtx& ctx);
  void BindIntoModule(RtlirModule* mod, const std::string& hier_path,
                      bool under_bind, BindWalkCtx& ctx);
  const ModuleDecl* CreateBoundInstance(BindDirective* bd, RtlirModule* target);
  void ConnectBoundInstances(RtlirModule* target, std::size_t first,
                             const std::vector<const ModuleDecl*>& bound);

  void ValidateInterfaceConnections(RtlirModule* top);
  void WalkInterfaceConnections(RtlirModule* mod,
                                std::unordered_set<RtlirModule*>& visited);

  void ApplyConfigParamOverrides(const ModuleItem* item,
                                 const ModuleDecl* child_decl,
                                 ParamList& child_params,
                                 const ScopeMap& parent_scope,
                                 std::vector<std::string_view>& locked);
};

}  // namespace delta
