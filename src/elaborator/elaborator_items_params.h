#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/dollar_parameter_values.h"
#include "elaborator/elaborator.h"
#include "elaborator/net_data_type.h"
#include "elaborator/param_value_assignability.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

std::optional<int64_t> FoldRealValueAsInteger(const Expr* expr,
                                              const ScopeMap& scope);

std::optional<int64_t> FoldParamValueRoundingReal(const Expr* value,
                                                  const DataType& type,
                                                  const ScopeMap& scope);

void ResolveConstantValue(RtlirParamDecl& pd, const Expr* init,
                          const DataType& type, const ScopeMap& scope);

bool HasRealOperand(const Expr* expr);

bool IsRealConstant(const Expr* expr);

bool IsShortrealValue(const Expr* expr);

bool TakesItsRangeFromItsValue(const DataType& type);

bool TakesItsTypeFromItsValue(const DataType& type);

bool HoldsRealValue(const DataType& type, const Expr* value);

struct InstanceParamAssignments {
  const Elaborator::ParamList& params;
  ScopeMap scope;
  const RtlirModule* module;
  std::vector<std::string_view> blocks;
};

const Elaborator::ParamOverride* FindParamOverride(
    const Elaborator::ParamList& params, std::string_view name);

DataType TypeParamOverrideToDataType(const Expr* expr,
                                     const CompilationUnit* unit,
                                     DiagEngine& diag, SourceLoc loc);

const Expr* UntypedPattern(const Expr* value);

bool TakesValueWhole(const RtlirParamDecl& pd, const Expr* value,
                     const TypedefMap& typedefs);

bool ApplyParamOverride(RtlirParamDecl& pd,
                        const InstanceParamAssignments& assigns,
                        std::string_view pname, const TypedefMap& typedefs,
                        Arena& arena);

void ReportInstanceOverrideType(const RtlirParamDecl& pd,
                                const InstanceParamAssignments& assigns,
                                const ParamValueScope& target,
                                DiagEngine& diag);

void CheckDollarOverride(const InstanceParamAssignments& assigns,
                         const DollarParamValue& param,
                         const TypeShapeTables& tables, DiagEngine& diag);

class BodyParamAssignmentsGuard {
 public:
  explicit BodyParamAssignmentsGuard(const InstanceParamAssignments* assigns);
  ~BodyParamAssignmentsGuard();
  BodyParamAssignmentsGuard(const BodyParamAssignmentsGuard&) = delete;
  BodyParamAssignmentsGuard& operator=(const BodyParamAssignmentsGuard&) =
      delete;

 private:
  const InstanceParamAssignments* prev_;
};

const InstanceParamAssignments* BodyParamAssignments();

class BodyParamsAhead {
 public:
  BodyParamsAhead(const ModuleDecl& decl, RtlirModule& mod,
                  const TypeShapeTables& tables, ScopeMap scope, Arena& arena);
  ~BodyParamsAhead();
  BodyParamsAhead(const BodyParamsAhead&) = delete;
  BodyParamsAhead& operator=(const BodyParamsAhead&) = delete;

 private:
  RtlirModule& mod_;
  size_t own_count_;
};

std::vector<std::string_view> OverridableParamNames(const ModuleDecl* decl);

bool PushInstParamAssignment(const ModuleDecl* child_decl,
                             std::string_view pname, const Expr* pexpr,
                             const ScopeMap& parent_scope,
                             Elaborator::ParamList& child_params);

std::vector<std::pair<std::string_view, Expr*>> AssignableConfigParams(
    const ModuleDecl* child_decl,
    const std::vector<std::pair<std::string_view, Expr*>>& override_params,
    SourceLoc loc, DiagEngine& diag);

bool HoldsOneReal(const RtlirParamDecl& pd);

const DataType& TakeTypedefArray(RtlirParamDecl& pd, const DataType& written,
                                 const TypeShapeTables& tables, Arena& arena);

void FoldParamUnpackedBounds(RtlirParamDecl& pd, const ScopeMap& scope);

void RecordTypeParamActual(RtlirParamDecl& pd,
                           const std::vector<RtlirParamDecl>& earlier,
                           const TypedefMap& typedefs, Arena& arena);

}  // namespace delta
