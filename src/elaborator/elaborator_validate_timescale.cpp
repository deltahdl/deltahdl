#include <cstddef>
#include <functional>
#include <string_view>
#include <utility>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/class_property_cont_assign.h"
#include "elaborator/const_eval.h"
#include "elaborator/covergroup_variables.h"
#include "elaborator/declaration_patterns.h"
#include "elaborator/declared_types.h"
#include "elaborator/default_pattern_values.h"
#include "elaborator/dollar_contexts.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/instance_local_types.h"
#include "elaborator/net_data_type.h"
#include "elaborator/nettype_uses.h"
#include "elaborator/new_placement.h"
#include "elaborator/rtlir.h"
#include "elaborator/time_literal_scale.h"
#include "elaborator/unit_scope_switch.h"
#include "elaborator/unpacked_dim_reads.h"
#include "elaborator/virtual_interface_target.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

void CheckInnerDeclaredTypes(
    const ModuleDecl* decl, const AggregateShapeCtx& ctx,
    const std::function<const ModuleDecl*(std::string_view)>& find_module,
    const std::function<bool(std::string_view)>& names_covergroup) {
  ForEachInnerDeclaredType(decl, [&](const DeclaredType& declared) {
    CheckDeclaredTypeRules(declared, ctx, names_covergroup);
    ValidateVirtualInterfaceType(declared.type, declared.loc, find_module,
                                 ctx.diag);
  });
}

InstanceParams InstanceParamsOf(const RtlirModule& mod) {
  InstanceParams instance_params;
  for (const auto& param : mod.params) {
    if (param.is_unbounded) instance_params.unbounded.insert(param.name);
    if (param.from_override) instance_params.overridden.insert(param.name);
    if (param.resolved_type != nullptr)
      instance_params.types.emplace(param.name, param.resolved_type);
  }
  return instance_params;
}

}  // namespace

void Elaborator::ValidateModuleConstraints(const ModuleDecl* decl,
                                           RtlirModule* mod) {
  const ScopeMap kScope = BuildConstantScope(mod);
  replicate_multiplier_scope_ = kScope;
  streaming_slice_size_scope_ = kScope;
  array_query_dim_scope_ = kScope;
  array_arg_dim_scope_ = kScope;
  pla_ascending_scope_ = procedural_typedef_scope_ = kScope;
  for (const auto* item : decl->items) {
    ValidateItemConstraints(item, *mod, kScope);
  }
  using DeclCheck = void (Elaborator::*)(const ModuleDecl*);
  using PlainCheck = void (Elaborator::*)();
  static constexpr DeclCheck kDeclChecks[] = {
      &Elaborator::ValidatePackageImportRules,
      &Elaborator::ValidateScopeRules,
      nullptr,
      &Elaborator::ValidateInputPortAssignments,
      &Elaborator::ValidatePatterns,
      &Elaborator::ValidateDisableTargets,
      &Elaborator::ValidateFinalTaskEnables,
      nullptr,
      &Elaborator::AdoptProceduralTypedefDims,
      &Elaborator::ValidateDynamicElementsWrittenInBodies,
      &Elaborator::ValidateDynamicElementsOutsideProcedures,
      &Elaborator::ValidateArrayQueryOnDynamicType,
      &Elaborator::ValidateArrayQueryOnVariableDim,
      &Elaborator::ValidateRandomSeedType,
      &Elaborator::ValidatePlaOutputTerms,
      &Elaborator::ValidateStringOutputTaskTargets,
      &Elaborator::ValidatePlaAscendingOrder,
      &Elaborator::ValidateBitsCallRestrictions,
      &Elaborator::ValidateBitVectorFunctionArgs,
      &Elaborator::ValidateAutomaticVarProcWrites,
      &Elaborator::ValidatePathsToLocalVariables,
      &Elaborator::ValidateJumpStatements,
      &Elaborator::ValidateRandsequenceProductionNames,
      &Elaborator::ValidateForeachLoops,
      &Elaborator::ValidatePartSelectBounds,
      &Elaborator::ValidateSpecparamInParams,
      &Elaborator::ValidateHierRefInDeclRange,
      &Elaborator::ValidateEnumAssignments,
      &Elaborator::ValidateConstAssignments,
      &Elaborator::ValidateArrayAssignments,
      &Elaborator::ValidateAssocArraySlices,
      &Elaborator::ValidateAssocWildcardTraversal,
      &Elaborator::ValidateAssocIndexSelect,
      &Elaborator::ValidateAssocConcatTarget,
      &Elaborator::ValidateAggregateOperands,
      &Elaborator::ValidateArrayPatternElemType,
      &Elaborator::ValidateProceduralArrayPatterns,
      &Elaborator::ValidateReplicateTargetingArray,
      &Elaborator::ValidateArrayElementPartSelect,
      &Elaborator::ValidateUnpackedArrayConcatNesting,
      &Elaborator::ValidateClassHandleOps,
      &Elaborator::ValidateChandleOps,
      &Elaborator::ValidateVirtualInterfaceOps,
      &Elaborator::ValidateEventOps,
      &Elaborator::ValidateVirtualInterfaceClocking,
      &Elaborator::ValidateInterfaceObjectAccess,
      &Elaborator::ValidateDeferredAssertionActions,
      &Elaborator::ValidateAggregateComparisons,
      &Elaborator::ValidateTypeRefComparisons,
      &Elaborator::ValidateTypeRefArgs,
      &Elaborator::ValidateGetpatternUses,
      &Elaborator::ValidateTaggedUnionMembers,
      &Elaborator::ValidateRealOperatorRestrictions,
      &Elaborator::ValidateCastOperations,
      &Elaborator::ValidateAssignInExprRestrictions,
      &Elaborator::ValidateLetScope,
      &Elaborator::ValidateSelectOnConcatLvalue,
      &Elaborator::ValidateReplicateLvalue,
      &Elaborator::ValidateStringConcatLvalue,
      &Elaborator::ValidateReplicateMultiplier,
      &Elaborator::ValidateStreamingConcatContext,
      &Elaborator::ValidateBitStreamCast,
      &Elaborator::ValidateSubroutineCallArgs,
      &Elaborator::ValidateRefArgActuals,
      &Elaborator::ValidateArrayArgTypes,
      &Elaborator::ValidateLocalProtectedAccess,
      &Elaborator::ValidateConstPropertyWritesFromOutside,
      &Elaborator::ValidateParameterizedScopeResolution,
      &Elaborator::ValidateRestrictedScopePrefixUsage,
      &Elaborator::ValidateStaticMethodBodies,
      &Elaborator::ValidateClassMethodBodies,
      &Elaborator::ValidateThisUsage,
  };
  static constexpr PlainCheck kPlainChecks[] = {
      &Elaborator::ValidateMixedAssignments,
      &Elaborator::ValidateProceduralNetAssign,
  };
  size_t plain_idx = 0;
  for (DeclCheck check : kDeclChecks) {
    if (check) {
      (this->*check)(decl);
    } else {
      (this->*kPlainChecks[plain_idx++])();
    }
  }
  unsized_concat_walks_.push_back({.mod = mod,
                                   .typedefs = typedefs_,
                                   .td_array_dims = td_array_dims_,
                                   .var_array_info = var_array_info_,
                                   .class_var_types = class_var_types_,
                                   .class_names = class_names_});
  CheckIsunboundedArgs(decl, mod, diag_);
  CheckTimeformatArgs(decl, diag_);
  const InstanceParams kInstanceParams = InstanceParamsOf(*mod);
  CheckDollarOperands(decl, *unit_, kInstanceParams, diag_);
  CheckModuleDeclPatterns(
      *decl, kInstanceParams.overridden,
      {typedefs_, td_array_dims_, var_types_, {kScope, kScope}},
      {aggregate_typedef_names_, diag_});
  CheckVariableReadsInUnpackedDims(decl, var_types_, diag_);
  CheckUntypedDefaultPatternValues(decl, diag_);
  CheckContinuousPropertyWrites(decl, class_var_types_, unit_, diag_);
  CheckInstanceLocalTypeAssignments(decl, unit_, diag_);
  CheckNettypeUses(decl, *unit_, nettype_names_, diag_);
  const TypeShapeTables kShapeTables{typedefs_, td_array_dims_, class_names_};
  CheckNewPlacement(decl, kShapeTables, diag_);
  CheckInnerDeclaredTypes(
      decl, {kShapeTables, &kScope, diag_},
      [this](std::string_view name) { return FindModuleInScope(name); },
      [this, mod](std::string_view name) {
        return mod != nullptr && VisibleCovergroup(name, mod, unit_) != nullptr;
      });
}

void Elaborator::RunUnsizedConcatWalks(const RtlirDesign& design) {
  const RtlirModule* outer_mod = type_ref_mod_;
  const ScopeMap kOuterScope = replicate_multiplier_scope_;
  for (UnsizedConcatWalk& walk : unsized_concat_walks_) {
    const UnitScopeTables::Switch kUnitScope(*this, walk.mod->decl);
    std::swap(typedefs_, walk.typedefs);
    std::swap(td_array_dims_, walk.td_array_dims);
    std::swap(var_array_info_, walk.var_array_info);
    std::swap(class_var_types_, walk.class_var_types);
    std::swap(class_names_, walk.class_names);
    type_ref_mod_ = walk.mod;
    replicate_multiplier_scope_ = BuildConstantScope(walk.mod);
    ValidateUnsizedInConcat(walk.mod->decl);
    std::swap(typedefs_, walk.typedefs);
    std::swap(td_array_dims_, walk.td_array_dims);
    std::swap(var_array_info_, walk.var_array_info);
    std::swap(class_var_types_, walk.class_var_types);
    std::swap(class_names_, walk.class_names);
  }
  unsized_concat_walks_.clear();
  type_ref_mod_ = outer_mod;
  replicate_multiplier_scope_ = cu_param_scope_;
  ValidateUnsizedOutsideModules(design.top_modules);
  replicate_multiplier_scope_ = kOuterScope;
}

namespace {

struct DeclaredTimescale {
  bool unit;
  bool precision;
};

DeclaredTimescale DeclaredBy(const ModuleDecl* decl) {
  return {.unit = decl->has_timeunit, .precision = decl->has_timeprecision};
}

DeclaredTimescale DeclaredBy(const PackageDecl* pkg) {
  return {.unit = pkg->has_timeunit, .precision = pkg->has_timeprecision};
}

DeclaredTimescale DeclaredBy(const CompilationUnit* cu) {
  return {.unit = cu->has_cu_timeunit, .precision = cu->has_cu_timeprecision};
}

DeclaredTimescale DirectiveTimescale(bool has_timescale) {
  return {.unit = has_timescale, .precision = has_timescale};
}

struct TimescaleScan {
  bool any_specified = false;
  bool any_unspecified = false;
  SourceLoc unspecified_loc;
};

void ClassifyTimescaleElement(const DeclaredTimescale& own,
                              const DeclaredTimescale& directive,
                              const DeclaredTimescale& cu, SourceLoc loc,
                              TimescaleScan& scan) {
  bool has_unit = own.unit || directive.unit || cu.unit;
  bool has_prec = own.precision || directive.precision || cu.precision;
  if (has_unit && has_prec) {
    scan.any_specified = true;
  } else {
    if (!scan.any_unspecified) scan.unspecified_loc = loc;
    scan.any_unspecified = true;
  }
}

void CheckTimescaleOrder(const TimeScale& ts, SourceLoc loc, DiagEngine& diag) {
  if (EffectiveTimeOrder(ts.precision, ts.prec_magnitude) >
      EffectiveTimeOrder(ts.unit, ts.magnitude)) {
    diag.Error(loc, "time precision is less precise than the time unit",
               Subclause("3.14"));
  }
}

void CheckDesignElementTimescales(const ModuleDecl* decl, bool nested,
                                  const CompilationUnit& unit,
                                  DiagEngine& diag) {
  if (decl->is_extern) return;
  bool inherits_whole =
      nested && !decl->has_timeunit && !decl->has_timeprecision;
  if (!inherits_whole) {
    CheckTimescaleOrder(ModuleTimescale(decl, unit), decl->range.start, diag);
  }
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kNestedModuleDecl) {
      CheckDesignElementTimescales(item->nested_module_decl, true, unit, diag);
    }
  }
}

}  // namespace

static void ScanTimescaleElements(const CompilationUnit* unit,
                                  TimescaleScan& scan) {
  DeclaredTimescale cu = DeclaredBy(unit);

  for (const auto* list :
       {&unit->modules, &unit->interfaces, &unit->programs}) {
    for (const auto* decl : *list) {
      if (decl->is_extern) continue;
      ClassifyTimescaleElement(
          DeclaredBy(decl), DirectiveTimescale(decl->has_directive_timescale),
          cu, decl->range.start, scan);
    }
  }
  for (const auto* pkg : unit->packages) {
    ClassifyTimescaleElement(DeclaredBy(pkg),
                             DirectiveTimescale(pkg->has_directive_timescale),
                             cu, pkg->range.start, scan);
  }
}

void Elaborator::ValidateTimescaleConsistency() {
  TimescaleScan scan;
  UnitScopeTables::ForEachUnit(*this,
                               [&] { ScanTimescaleElements(unit_, scan); });

  if (scan.any_specified && scan.any_unspecified) {
    diag_.Error(scan.unspecified_loc,
                "some design elements specify time unit and precision while "
                "others do not",
                Subclause("3.14.2.3"));
  }
}

void Elaborator::ValidateTimescaleOrder() {
  for (const auto* list :
       {&unit_->modules, &unit_->interfaces, &unit_->programs}) {
    for (const auto* decl : *list) {
      CheckDesignElementTimescales(decl, false, *unit_, diag_);
    }
  }
  const TimeScale kUnitScale = CompilationUnitTimescale(*unit_);
  for (const auto* pkg : unit_->packages) {
    CheckTimescaleOrder(PackageTimescale(*pkg, kUnitScale), pkg->range.start,
                        diag_);
  }
}

}  // namespace delta
