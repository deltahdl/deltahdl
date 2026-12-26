#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <set>
#include <span>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_data.h"
#include "elaborator/net_data_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_ref_walks.h"
#include "elaborator/type_site_lookup.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

class BodyDeclScopes;
struct CallTarget;
struct ClassDecl;
struct ClassMember;
struct ConstraintItem;
struct CoverCrossDecl;
struct CoverPointDecl;
struct CovergroupDecl;
struct CovergroupValueRange;
struct DeclaredValue;
struct DeclaringScope;
struct SelectExpression;
struct SpecifyItem;
struct SpecifyTerminal;
struct PatternBodyPlace;
struct PatternBodyRules;
class Arena;
class DiagEngine;
struct Expr;
struct ExprTypeScope;

struct ConcatBlockDecl {
  std::string_view name;
  const std::vector<Expr*>* dims = nullptr;
  std::string_view type_name;
  const Expr* type_ref = nullptr;
  const DataType* type = nullptr;
  bool dims_taken = false;
  std::size_t selects = 0;
};

struct ConcatBlockShape {
  std::vector<Expr*> dims;
  std::string_view element;
};

inline ConcatBlockDecl ConcatDeclOf(std::string_view name,
                                    const std::vector<Expr*>& dims,
                                    const DataType& type) {
  return ConcatBlockDecl{.name = name,
                         .dims = &dims,
                         .type_name = type.type_name,
                         .type_ref = type.written_type_ref,
                         .type = &type,
                         .dims_taken = type.operand_dims_taken,
                         .selects = 0};
}

struct StreamScopeName {
  std::string_view name;
  const DataType* type = nullptr;
  const std::vector<Expr*>* dims = nullptr;
};

class ElaboratorOperationRules : public ElaboratorData {
 protected:
  ElaboratorOperationRules(Arena& arena, DiagEngine& diag,
                           CompilationUnit* unit)
      : arena_(arena), diag_(diag), unit_(unit) {}

  void ValidateAssocConcatTarget(const ModuleDecl* decl);
  void WalkStmtsForAssocConcatTarget(const Stmt* s);
  void CheckAssocConcatTargetInAssign(const Stmt* s);
  bool DeclaresAssocArray(const std::vector<Expr*>& dims) const;
  void CheckAssocConcatInit(const Expr* init, const std::vector<Expr*>& dims);

  void ValidateAggregateOperands(const ModuleDecl* decl);

  void ValidateArrayPatternElemType(const ModuleDecl* decl);
  void WalkStmtsForArrayPatternElemType(const Stmt* s);
  void CheckArrayPatternElemTypeInAssign(const Stmt* s);
  void CheckArrayPatternElemTypeInInit(const ModuleItem* item);
  void ValidateProceduralArrayPatterns(const ModuleDecl* decl);
  void CheckContinuousArrayPattern(const ModuleItem* item,
                                   const PatternBodyPlace& place,
                                   const PatternBodyRules& rules);
  std::unordered_map<std::string_view, const ModuleItem*>
      pattern_target_arrays_;
  void ValidateReplicateTargetingArray(const ModuleDecl* decl);
  void WalkStmtsForReplicateTargetingArray(const Stmt* s);
  void CheckReplicateTargetingArrayInAssign(const Stmt* s);
  void CheckReplicateTargetingArrayInit(const ModuleItem* item);

  void ValidateArrayElementPartSelect(const ModuleDecl* decl);
  void WalkStmtsForArrayElementPartSelect(const Stmt* s);
  void WalkExprForArrayElementPartSelect(const Expr* e);
  void CheckArrayElementPartSelectNode(const Expr* e);

  void ValidateUnpackedArrayConcatNesting(const ModuleDecl* decl);
  void WalkStmtsForArrayConcatNesting(const Stmt* s);
  void CheckNestedArrayConcatItems(const Expr* concat);
  void CheckArrayConcatItemTypes(const Expr* concat, const VarArrayInfo& info);
  void CheckArrayConcatNestingInAssign(const Stmt* s);
  void CheckArrayConcatNestingInInit(const ModuleItem* item);
  void CheckNullItemInArrayConcatAssign(const Stmt* s);

  void ValidateAggregateComparisons(const ModuleDecl* decl);
  void WalkExprForAggregateCompare(const Expr* expr);
  void CheckAggregateCompareOp(const Expr* expr);
  bool ReportNonEquivalentArrayOperands(const Expr* expr);
  std::optional<bool> ArrayOperandsEquivalent(const Expr* lhs,
                                              const Expr* rhs) const;
  void WalkStmtsForAggregateCompare(const Stmt* s);

  void ValidateTypeRefComparisons(const ModuleDecl* decl);
  void WalkExprForTypeRefCompare(const Expr* expr);
  void ReportTypeRefOperand(const Expr* operand, const Expr* op);
  void CheckTypeRefCompareOp(const Expr* expr);
  void WalkStmtsForTypeRefCompare(const Stmt* s);

  std::optional<DeclaredValue> CalledFunctionValue(const Expr* e) const;
  std::optional<DataType> CalledFunctionType(const Expr* e) const;
  DeclaringScope ScopeOfUnit() const;
  ScopeMap UnitProcedureConstants() const;
  DataType ReturnTypeOf(const ModuleItem& fn) const;
  DeclaredValue ReturnValueOf(const ModuleItem& fn) const;
  DataType InPackage(const DataType& type, const PackageDecl& pkg) const;
  DeclaredValue ValueInPackage(DeclaredValue value,
                               const PackageDecl* pkg) const;
  UnpackedArrayType InProcedurePackage(DataType written,
                                       const PackageDecl* pkg) const;
  const ModuleItem* BareNamedFunction(std::string_view name) const;
  std::optional<DataType> ClassScopedCallType(const Expr* scoped) const;
  std::optional<ClassSpecialization> ClassTypeOf(const DataType& type) const;
  std::optional<UnpackedArrayType> MemberTypeOf(
      const ClassSpecialization& handle, std::string_view name,
      const ScopeMap& constants) const;
  std::optional<UnpackedArrayType> ClassMemberType(
      const DataType& handle, std::string_view name,
      const ScopeMap& constants) const;
  std::optional<bool> DataTypesMatch(const DataType& a, const DataType& b,
                                     const ScopeMap& constants) const;
  std::optional<bool> TypeRefsMatch(const Expr* a, const Expr* b,
                                    const RtlirModule* mod) const;
  std::optional<UnpackedArrayType> ResolveTypeRefOperandArray(
      const Expr* op, const RtlirModule* mod = nullptr) const;
  std::optional<UnpackedArrayType> TypeRefOperandArray(
      const Expr* op, const RtlirModule* mod) const;
  std::optional<DataType> ResolveTypeRefOperandType(
      const Expr* op, const RtlirModule* mod = nullptr) const;
  TypeShapeTables ArrayTables() const;

  ScopeMap BuildParamScope(const RtlirModule* mod,
                           const std::vector<std::string_view>& scopes) const;
  ScopeMap BuildParamScope(const RtlirModule* mod) const;
  ScopeMap UnitParamScope() const;
  ScopeMap InstantiatingScope() const;

  ScopeMap ConstantsAmongLocals(const RtlirModule& mod) const;
  void InExprTypeScope(
      const RtlirModule& mod,
      const std::function<void(const ExprTypeScope&)>& use) const;
  void InUnitExprTypeScope(
      const std::function<void(const ExprTypeScope&)>& use) const;
  std::optional<DeclaredValue> UnitCallValue(const Expr* call) const;
  void ValidateUnitScopeTypeRefArgs();
  void ElaborateUnitScopeProcedures();
  std::vector<Expr*> ResolveUnitScopeTypeRef(
      DataType& dt, std::span<const ProceduralLocal> locals);
  void TypeUnitScopeNames(const std::function<void()>& register_names);
  bool InOperandScope(
      const RtlirModule* mod,
      const std::function<void(const ExprTypeScope&)>& use) const;
  std::optional<DataType> TypeRefExprType(const Expr* expr,
                                          const RtlirModule* mod) const;
  std::optional<UnpackedArrayType> TypeRefArrayType(
      const Expr* expr, const RtlirModule* mod) const;
  std::optional<UnpackedArrayType> TypeRefValueArray(
      const Expr* ref, const RtlirModule* mod) const;
  std::vector<Expr*> TypeRefUnpackedDims(const Expr* ref,
                                         const RtlirModule* mod) const;
  std::optional<int64_t> EvalConstTypeRefCompare(
      const Expr* expr, const RtlirModule* mod = nullptr) const;
  std::optional<int64_t> EvalUnitConstTypeRefCompare(const Expr* expr);
  TypeRefComparer type_ref_compare_ = [this](const Expr* expr,
                                             const RtlirModule* mod) {
    if (mod != nullptr || type_ref_in_unit_procedure_)
      return EvalConstTypeRefCompare(expr, mod);
    return EvalUnitConstTypeRefCompare(expr);
  };

  void ValidateTypeRefArgs(const ModuleDecl* decl);
  void WalkItemExprsForTypeRefArg(const ModuleItem* item);
  void WalkExprForTypeRefArg(const Expr* expr);
  void WalkStmtsForTypeRefArg(const Stmt* s);
  void CheckTypeRefArgInner(const Expr* inner, SourceLoc loc,
                            const RtlirModule* mod);
  bool ReportHierarchicalArg(const Expr* inner, SourceLoc loc);
  void ReportDynamicElementArg(const Expr* inner, SourceLoc loc,
                               const RtlirModule* mod);
  void CheckDynamicElementArgsOfStmt(const Stmt* s, const RtlirModule* mod);
  bool TypeRefArgUsesDynamicElement(const Expr* e,
                                    const RtlirModule* mod) const;
  bool IsHierarchicalMemberAccess(const Expr* e) const;
  bool NamesSelectableValue(const Expr* root) const;
  bool NamesModuleValue(std::string_view name) const;
  static bool DeclaresSelectableType(const DataType& type);
  bool DeclaresSelectableValue(const std::vector<ModuleItem*>& items,
                               std::string_view name) const;
  bool ImportsSelectableValue(const std::vector<ModuleItem*>& items,
                              std::string_view name) const;
  const ModuleDecl* TypeRefModule() const;
  bool TypeRefArgHasMemberAccess(const Expr* e) const;
  struct BlockValue {
    std::string_view name;
    bool selectable;
    const DataType* type;
    const std::vector<Expr*>* dims;
  };
  std::vector<BlockValue> type_ref_block_vars_;
  const BlockValue* InnermostBlockValue(std::string_view name) const;
  void InLocals(std::span<const ProceduralLocal> locals,
                const std::function<void()>& use);
  const ModuleDecl* type_ref_module_ = nullptr;
  const RtlirModule* type_ref_mod_ = nullptr;
  const PackageDecl* type_ref_package_ = nullptr;
  std::vector<UnitScopeTypeRef> unit_scope_type_refs_;
  std::vector<TypeRefCompareResult> unit_type_ref_compares_;
  bool type_ref_in_unit_procedure_ = false;
  std::set<std::tuple<uint32_t, uint32_t, uint32_t>> reported_type_ref_args_;
  bool TypeRefArgIsReported(const Expr* inner) const;
  void MarkTypeRefArgReported(const Expr* inner);
  TypeRefResolver ResolverAmongLocals(
      const RtlirModule* mod,
      std::function<void(DataType&, SourceLoc)> resolve);

  void ValidateTaggedUnionMembers(const ModuleDecl* decl);

  void ValidateRealOperatorRestrictions(const ModuleDecl* decl);
  void WalkExprForRealOps(const Expr* expr);
  void WalkStmtsForRealOps(const Stmt* s);
  void WalkItemsForRealOps(const std::vector<ModuleItem*>& items);
  void WalkSubroutineForRealOps(const ModuleItem* item);

  void ValidateCastOperations(const ModuleDecl* decl);
  void WalkExprForCast(const Expr* expr);
  void WalkStmtsForCast(const Stmt* s);
  void CheckCastExpr(const Expr* expr);
  void CheckSigningSystemCallExpr(const Expr* expr);
  bool CastOperandIsReal(const Expr* operand) const;
  bool CastOperandIsNonIntegral(const Expr* operand) const;
  std::unordered_set<std::string_view> cast_unpacked_structs_;

  void ValidateLetScope(const ModuleDecl* decl);
  void CheckLetUsedBeforeDeclared(const ModuleDecl* decl);
  void CheckLetReferencedHierarchically(const ModuleDecl* decl);
  void CheckLetActualTypes(const ModuleDecl* decl);
  void CheckUnitLetActualTypes();

  void ValidateAssignInExprRestrictions(const ModuleDecl* decl);
  void WalkExprForAssignInExpr(const Expr* expr);
  void WalkStmtsForAssignInExpr(const Stmt* s);

  void ValidateUnsizedInConcat(const ModuleDecl* decl);
  void ValidateUnsizedOutsideModules(const std::vector<RtlirModule*>& tops);
  void EnterConcatScope(const std::vector<ModuleItem*>& items, SiteKind kind);
  void WalkScopeForUnsizedInConcat(const std::vector<ModuleItem*>& items,
                                   SiteKind kind);
  void WalkItemForUnsizedInConcat(const ModuleItem* item);
  void WalkSubroutineForUnsizedInConcat(const ModuleItem* sub);
  void WalkGenerateForUnsizedInConcat(const ModuleItem* item);
  void WalkGenerateBodyForUnsizedInConcat(const std::vector<ModuleItem*>& body);
  void WalkClassForUnsizedInConcat(const ClassDecl* cls);
  void WalkAssertionForUnsizedInConcat(const ModuleItem* item);
  void WalkClockingForUnsizedInConcat(const ModuleItem* item);
  void WalkEventsForUnsizedInConcat(const std::vector<EventExpr>& events);
  void WalkCovergroupForUnsizedInConcat(const CovergroupDecl* group);
  void WalkSpecifyForUnsizedInConcat(const ModuleItem* item);
  void WalkConstraintsForUnsizedInConcat(
      const std::vector<ConstraintItem*>& items);
  void WalkClassMemberForUnsizedInConcat(const ClassMember* member);
  void WalkTypeForUnsizedInConcat(const DataType& type);
  void WalkSpecifyItemForUnsizedInConcat(const SpecifyItem& item);
  void WalkTerminalForUnsizedInConcat(const SpecifyTerminal& terminal);
  void WalkCoverPointForUnsizedInConcat(const CoverPointDecl& point);
  void WalkCoverCrossForUnsizedInConcat(const CoverCrossDecl& cross);
  void WalkSelectForUnsizedInConcat(const SelectExpression* select);
  void WalkRangesForUnsizedInConcat(
      const std::vector<CovergroupValueRange>& ranges);
  void ReportUnsizedConcatItems(const std::vector<SourceLoc>& found);
  struct ConcatHeaderParams {
    const std::vector<std::pair<std::string_view, Expr*>>& values;
    const std::vector<DataType>& types;
    const std::unordered_map<std::string_view, std::vector<Expr*>>& dims;
  };
  void CheckHeaderParamsUnsizedInConcat(const ConcatHeaderParams& header);
  void CheckInitUnsizedInConcat(const ConcatBlockDecl& decl, const Expr* init);
  const ClassDecl* MethodOwnerOf(const ModuleItem& sub) const;
  void CheckVarInitUnsizedInConcat(const ModuleItem* item);
  void CheckContAssignUnsizedInConcat(const ModuleItem* item);
  bool IsUnpackedArrayConcatTarget(const Expr* lhs) const;
  void WalkExprForUnsizedInConcat(const Expr* expr);
  void WalkCallArgsForUnsizedInConcat(const Expr* expr);
  std::vector<bool> ArgsBoundToUnpackedArrays(const Expr* call) const;
  CallTarget SubroutineCalledBy(const Expr* call) const;
  bool FormalIsUnpackedArray(const FunctionArg& formal,
                             const CallTarget& callee) const;
  void WalkStmtsForUnsizedInConcat(const Stmt* s);
  void WalkOtherStmtExprsForUnsizedInConcat(const Stmt* s);
  void WalkDelaysAndTerminalsForUnsizedInConcat(const ModuleItem* item);
  void WalkItemsOrExprForUnsizedInConcat(const Expr* e, bool is_array_concat);
  void CheckBlockVarInitUnsizedInConcat(const Stmt* s);
  std::optional<size_t> QueueOfArraysItemArg(const Expr* call) const;
  bool QueueOfArraysDims(const std::vector<Expr*>& dims,
                         std::string_view elem_type) const;
  bool NamesQueueOfArrays(const Expr* receiver) const;
  std::optional<ConcatBlockDecl> ReceiverDecl(const Expr* receiver) const;
  using TypesFollowed = std::unordered_set<const DataType*>;
  std::optional<ConcatBlockDecl> TypeReferenced(
      const ConcatBlockDecl& decl) const;
  ConcatBlockShape ShapeOfDecl(const ConcatBlockDecl& decl) const;
  ConcatBlockShape ShapeFollowing(const ConcatBlockDecl& decl,
                                  TypesFollowed& followed) const;
  std::optional<ConcatBlockDecl> NamedQueueDecl(std::string_view name) const;
  std::optional<ConcatBlockDecl> LocalDeclOf(std::string_view name) const;
  bool DeclIsUnpackedArray(const ConcatBlockDecl& decl) const;
  bool ReachesUnpackedArray(const Expr* target) const;
  bool DeclSelectsArray(const Expr* sel) const;
  std::optional<ConcatBlockDecl> ClassSelfMemberDecl(const Expr* access) const;
  std::optional<ConcatBlockDecl> SiteTypedefDecl(const DataType& type) const;
  TypeSite ConcatSite() const;
  std::vector<const ClassDecl*> ConcatClasses() const;
  std::optional<ConcatBlockDecl> MemberQueueDecl(const Expr* access) const;
  ConcatBlockDecl StructMemberDecl(const StructMember& member) const;
  std::optional<ConcatBlockDecl> MemberDeclOf(const ConcatBlockDecl& holder,
                                              std::string_view member,
                                              TypesFollowed& followed) const;
  const ClassDecl* DeclaredClass(const DataType& type) const;
  std::optional<ConcatBlockDecl> GenerateBlockDecl(const Expr* access) const;
  const ClassDecl* ClassNamedBy(const Expr* prefix) const;
  std::optional<ConcatBlockDecl> ClassPropertyDecl(std::string_view cls_name,
                                                   std::string_view name) const;
  const ModuleDecl* InstanceScopeOf(const Expr* access,
                                    std::vector<std::string_view>& path) const;
  std::vector<ConcatBlockDecl> block_decls_;
  bool returns_unpacked_array_ = false;
  std::unordered_map<std::string_view, const DataType*> concat_target_types_;
  bool SelectsArrayElementArray(const Expr* sel) const;
  std::optional<size_t> StructMemberUnpackedDims(const Expr* lhs) const;
  size_t MemberUnpackedDims(const Expr* access) const;
  size_t ClassPropertyUnpackedDims(std::string_view cls_name,
                                   std::string_view name) const;
  size_t InstanceUnpackedDims(const Expr* access) const;
  const ModuleDecl* InterfaceNamedBy(std::string_view root) const;
  const ModuleDecl* concat_scope_ = nullptr;
  const std::vector<ModuleItem*>* concat_items_ = nullptr;
  SiteKind concat_site_kind_ = SiteKind::kModule;
  const ClassDecl* concat_class_ = nullptr;
  std::vector<const ModuleItem*> block_typedefs_;
  std::unordered_set<const Expr*> walked_member_defaults_;
  const std::vector<RtlirModule*>* concat_tops_ = nullptr;
  const RtlirModule* ConcatTopNamed(std::string_view name) const;

  void ValidateSelectOnConcatLvalue(const ModuleDecl* decl);
  void CheckSelectOnConcatLvalue(const Expr* lhs);
  void WalkStmtsForSelectOnConcatLvalue(const Stmt* s);

  void ValidateReplicateLvalue(const ModuleDecl* decl);
  void CheckReplicateLvalue(const Expr* lhs);
  void WalkStmtsForReplicateLvalue(const Stmt* s);

  void ValidateReplicateMultiplier(const ModuleDecl* decl);
  void WalkExprForReplicateMultiplier(const Expr* expr);
  void WalkStmtsForReplicateMultiplier(const Stmt* s);

  void ValidateStringConcatLvalue(const ModuleDecl* decl);
  void CheckStringConcatLvalue(const Expr* lhs);
  void WalkStmtsForStringConcatLvalue(const Stmt* s);
  bool ConcatContainsStringElement(const Expr* expr);

  void ValidateStreamingConcatContext(const ModuleDecl* decl);
  void ValidateStreamingItem(const ModuleItem* item);
  void WalkExprForStreamingContext(const Expr* expr, bool is_valid_context);
  void WalkStmtsForStreamingContext(const Stmt* s);
  std::unordered_map<std::string_view, const DataType*> stream_operand_types_;
  void CheckStreamingSourceTargetType(const Expr* lhs, const Expr* rhs);
  std::vector<StreamScopeName> stream_scope_names_;
  const DataType* StreamNameType(std::string_view name) const;
  bool IsNonBitStreamType(const DataType& type) const;
  void ReportStreamIntoNonBitStream(const Expr* rhs, const DataType& target,
                                    SourceLoc loc);
  void CheckStreamingUnpackSourceType(const Expr* lhs, const Expr* rhs);
  bool StreamNameIsAssoc(std::string_view name) const;
  void ReportAssocTakesStream(std::string_view name, SourceLoc loc);
  void CheckStreamedAssocTarget(const Expr* target);
  void CheckStreamInitializer(const StreamScopeName& declared, const Expr* init,
                              SourceLoc loc);
  void WalkBitsOperands(const Expr* expr);
  void ReportBitsOfNonBitStream(const Expr* expr);
  std::optional<DataTypeKind> OperandNonBitStreamKind(
      const Expr* operand) const;
  std::optional<DataTypeKind> TypeRefNonBitStreamKind(const Expr& ref) const;
  std::optional<DataTypeKind> MemberAccessNonBitStreamKind(
      const Expr* access) const;
  const DataType* OperandType(const Expr* e) const;
  const DataType* TypeNamed(std::string_view name) const;
  const StructMember* SelectedMember(const Expr* access) const;
  const DataType* SelectedMemberType(const Expr* access) const;

  void ValidateBitStreamCast(const ModuleDecl* decl);
  void WalkExprForBitStreamCast(const Expr* expr);
  void WalkStmtsForBitStreamCast(const Stmt* s);
  void CheckBitStreamCastExpr(const Expr* expr);
  std::unordered_map<std::string_view, const DataType*> bit_stream_var_types_;
  Arena& arena_;
  DiagEngine& diag_;
  CompilationUnit* unit_;
};

}  // namespace delta
