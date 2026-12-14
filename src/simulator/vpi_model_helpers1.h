#pragma once

#include <string>
#include <string_view>
#include <vector>

#include "simulator/vpi_object.h"

namespace delta {

struct Expr;

bool VpiIsInstanceType(int type);

VpiHandle VpiInstanceOf(VpiHandle obj);

VpiHandle VpiModuleOf(VpiHandle obj);

int VpiMemoryIterationItemType();

std::string VpiCompilationUnitFullName(std::string_view object_path);

bool VpiHandleByNameAccessible(const VpiObject& obj);

int VpiSmallestTimePrecision(const std::vector<int>& precisions);

bool VpiIsAssertionType(int type);

bool VpiIsConstraintItemType(int type);

VpiHandle VpiConstraintConditionExpr(VpiHandle container);

void VpiCollectConstraintExprs(VpiObject* ref, VpiObject* iter);

bool VpiIsConstraintExprContainerType(int type);

bool VpiIsClassMethodType(int type);

bool VpiIsClassMemberValueType(int type);

bool VpiIsConcurrentAssertionType(int type);

bool VpiIsConcurrentAssertionPropertyType(int type);

VpiHandle VpiConcurrentAssertionProperty(VpiHandle assertion);

VpiHandle VpiConcurrentAssertionClockingEvent(VpiHandle assertion);

bool VpiConcurrentAssertionHasPassStmt(int type);

bool VpiConcurrentAssertionHasElseStmt(int type);

VpiHandle VpiConcurrentAssertionStmt(VpiHandle assertion);

VpiHandle VpiConcurrentAssertionElseStmt(VpiHandle assertion);

bool VpiIsImmediateAssertionType(int type);

bool VpiImmediateAssertionHasElseStmt(int type);

VpiHandle VpiImmediateAssertionExpr(VpiHandle assertion);

VpiHandle VpiImmediateAssertionStmt(VpiHandle assertion);

VpiHandle VpiImmediateAssertionElseStmt(VpiHandle assertion);

bool VpiIsSequenceExprType(int type);

struct VpiSequenceFormal {
  VpiHandle default_value = nullptr;
};

std::vector<VpiHandle> VpiSequenceInstArguments(
    const std::vector<VpiSequenceFormal>& formals,
    const std::vector<VpiHandle>& provided);

VpiHandle VpiSequenceInstDecl(VpiHandle sequence_inst);

bool VpiIsMatchItemType(int type);

std::vector<VpiHandle> VpiExprMatchItems(VpiHandle expr);

bool VpiIsPropertyExprType(int type);

std::vector<VpiHandle> VpiNexttimeOperands(VpiHandle property,
                                           VpiHandle constant,
                                           bool constant_differs_from_one);

std::vector<VpiHandle> VpiAlwaysEventuallyOperands(VpiHandle property,
                                                   VpiHandle left_range,
                                                   VpiHandle right_range);

std::vector<VpiHandle> VpiCaseItemConditions(VpiHandle case_item);

bool VpiIsPatternType(int type);

VpiHandle VpiPatternOf(VpiHandle pattern);

VpiHandle VpiCaseConditionExpr(VpiHandle case_stmt);

bool VpiIsCaseItemConditionType(int type);

VpiHandle VpiClockingEvent(VpiHandle obj);

VpiHandle VpiCasePropertyConditionExpr(VpiHandle case_property);

std::vector<VpiHandle> VpiPropFormals(VpiHandle property_decl);

int VpiPropFormalDirection(bool is_local_variable_argument);

VpiHandle VpiPropFormalInitExpr(VpiHandle formal);

struct VpiPropertyFormal {
  VpiHandle default_value = nullptr;
};

std::vector<VpiHandle> VpiPropertyInstArguments(
    const std::vector<VpiPropertyFormal>& formals,
    const std::vector<VpiHandle>& provided);

VpiHandle VpiPropertyInstDecl(VpiHandle property_inst);

std::vector<VpiHandle> VpiSeqFormals(VpiHandle sequence_decl);

VpiHandle VpiSeqDeclBodyExpr(VpiHandle sequence_decl);

VpiHandle VpiSeqFormalInitExpr(VpiHandle formal);

struct VpiLetFormal {
  VpiHandle default_value = nullptr;
};

VpiHandle VpiLetFormalDefault(VpiHandle formal);

std::vector<VpiHandle> VpiLetExprArguments(
    const std::vector<VpiLetFormal>& formals,
    const std::vector<VpiHandle>& provided);

bool VpiIsTfCallType(int type);

bool VpiIsMethodCallType(int type);

bool VpiIsTfCallArgumentType(int type);

void VpiMakeEmptyArgument(VpiHandle arg);

void VpiMakeNullArgument(VpiHandle arg);

bool VpiSimpleExprBitSelectConstantSelect(bool all_indices_constant,
                                          bool parent_constant_select);

bool VpiBitSelectConstantSelectOf(VpiHandle select);

bool VpiIsDynamicPrefixSourceType(int type);

bool VpiObjectHasActual(int actual_origin, bool has_current_actual);

bool VpiIsExprType(int type);

bool VpiExpressionHasSideEffects(const VpiObject* obj);

bool VpiSourceExprHasSideEffects(const Expr* expr);

bool VpiObjectCarriesSourceDelay(int type);

VpiHandle VpiSourceDelayExpr(VpiHandle obj);

bool VpiIsAtomicStmtType(int type);

int VpiAssignmentOpType(std::string_view assign_operator);

bool VpiIsAlwaysType(int always_type);

std::vector<VpiHandle> VpiOperationOperands(VpiHandle operation);

bool VpiIsProcessType(int type);

VpiHandle VpiEventControlStmt(VpiHandle event_control);

VpiHandle VpiEventControlConditionExpr(VpiHandle event_control);

VpiHandle VpiDelayControlStmt(VpiHandle delay_control);

VpiHandle VpiDelayControlDelayExpr(VpiHandle delay_control);

bool VpiIsWhileOrRepeatType(int type);

VpiHandle VpiLoopConditionExpr(VpiHandle loop);

VpiHandle VpiDoWhileConditionExpr(VpiHandle loop);

VpiHandle VpiReturnConditionExpr(VpiHandle return_stmt);

bool VpiIsWaitType(int type);

bool VpiIsDisableType(int type);

VpiHandle VpiWaitConditionExpr(VpiHandle wait);

VpiHandle VpiOrderedWaitElseStmt(VpiHandle wait);

bool VpiIsContAssignKind(int type);

VpiHandle VpiRepeatControlExpr(VpiHandle repeat_control);

bool VpiIsDisableTargetType(int type);

VpiHandle VpiDisableExpr(VpiHandle disable);

bool VpiIsIfOrIfElseType(int type);

VpiHandle VpiIfConditionExpr(VpiHandle if_stmt);

VpiHandle VpiIfElseStmt(VpiHandle if_stmt);

VpiHandle VpiForConditionExpr(VpiHandle for_stmt);

bool VpiIsBlockItemDeclType(int type);

bool VpiBlockScopeIsScope(VpiHandle block);

bool VpiIsLoopControlVarType(int type);

bool VpiIsJoinType(int join_type);

bool VpiIsTaskFuncType(int type);

VpiHandle VpiTaskFuncStmt(VpiHandle task_func);

std::string VpiDecompileJoin(const std::vector<std::string>& pieces);

std::string VpiDecompileParenthesize(std::string_view inner);

}  // namespace delta
