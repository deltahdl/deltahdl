#include <string_view>
#include <unordered_map>

#include "elaborator/class_base_resolution.h"
#include "elaborator/class_default_specialization.h"
#include "elaborator/class_method_reads.h"
#include "elaborator/class_specialization_assignments.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_call_targets.h"
#include "elaborator/elaborator_class_constraints.h"
#include "elaborator/elaborator_validate_classes.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/implicit_variable_calls.h"
#include "elaborator/restricted_function_calls.h"
#include "elaborator/specparam_uses.h"
#include "elaborator/std_prototype_calls.h"
#include "elaborator/string_ranges.h"
#include "elaborator/type_param_restriction.h"
#include "elaborator/type_param_scope_prefix.h"
#include "parser/ast_type.h"

namespace delta {

void ElaboratorClassRules::RunPreElaborationClassValidations() {
  ValidateOutOfBlockDeclarations();

  ValidateFinalClassExtension();

  ValidateWeakReferenceMembers();

  ReportCallsInClassSpecializations(
      *unit_, ReportClassSpecializationsWithoutValues(*unit_, diag_), diag_);

  const std::unordered_map<std::string_view, DataTypeKind> kNoVariables;
  ScopeMap package_constants = cu_param_scope_;
  std::erase_if(package_constants, [](const auto& constant) {
    return !constant.first.contains('.');
  });
  ReportClassSpecializationAssignments(*unit_,
                                       {typedefs_,
                                        td_array_dims_,
                                        kNoVariables,
                                        {package_constants, package_constants}},
                                       {aggregate_typedef_names_, diag_});

  ReportMisusedSpecparams(*unit_, diag_);

  ReportRangesOfStrings(*unit_, diag_);

  ReportBasesNamingNoClass(*unit_, diag_);

  ValidateThisOutsideModules();

  ValidateParameterizedScopeOutsideModules();

  ValidateClassHandleOpsOutsideModules();

  ValidateLocalProtectedAccessOutsideModules();

  ValidateLocalConstructorBases();

  ValidateRestrictedScopePrefixInClasses();

  ReportUnitSpecializations({typedefs_, unit_, class_names_}, diag_);

  ReportUnitScopeTypeParamErrors({typedefs_, unit_, class_names_}, diag_);

  ReportClassTypeParamsOutsideRestrictions({typedefs_, unit_, class_names_},
                                           diag_);

  ValidateChainingConstructors();

  ValidateSuperRules();

  ValidateEmbeddedCovergroupAssign();

  ValidateEmbeddedCovergroupRules();

  ValidateClassMethodReads();

  ValidateDerivedCovergroupBase();

  ValidateConstClassProperties();

  ValidateVirtualMethodOverrides();

  ValidateAbstractClassRules();

  ValidateNestedClassEnclosingAccess();

  ValidateInterfaceClassRules();

  ClassConstraintValidator constraints(unit_, typedefs_, diag_);

  constraints.ValidateRandomVariableTypes();

  constraints.ValidateConstraintBlockNames();

  constraints.CompleteExternalConstraints();

  constraints.ValidateForeachConstraintDims();

  constraints.ValidateDistConstraints();

  constraints.ValidateUniqueConstraints();
  constraints.ValidateConstraintOperandTypes();

  constraints.ValidateSolveBeforeConstraints();

  constraints.ValidateSoftConstraintVariables();

  constraints.ValidateConstraintFunctionArgs();

  constraints.ValidateBuiltinRandomizationMethods();

  constraints.ValidateExternalConstraints();

  constraints.ValidateConstraintInheritance();

  ValidateForwardClassTypedefs();
}

void ElaboratorClassRules::ValidateClassMethodReads() {
  ReportClassMethodUnresolved(unit_, diag_);
  ReportClassMethodCalls(*unit_, diag_);
  ReportBareCallsAsImplicitVariables(*unit_, diag_);
  CheckStdPrototypeCalls(*unit_, diag_);
  ValidateUnitClassCallArgs(*unit_, diag_);
}

}  // namespace delta
