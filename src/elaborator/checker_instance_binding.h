#pragma once

#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/const_eval.h"
#include "elaborator/rtlir.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/expr_substitute.h"

namespace delta {

ModuleDecl* PackageCheckerNamedBy(const ModuleItem* item,
                                  const RtlirModule* mod,
                                  const CompilationUnit* unit);

ModuleDecl* DeclarationSeenAtTheEndOf(const RtlirModule& target,
                                      std::string_view name,
                                      const CompilationUnit* unit);

void CheckCheckerInstForm(const ModuleItem* item, const ModuleDecl* child,
                          DiagEngine& diag);

struct BoundActualScope;

struct BoundCheckerFormal {
  std::string_view name;
  std::optional<int64_t> value;
  bool is_settled = false;
};

using BoundCheckerFormals = std::vector<BoundCheckerFormal>;

BoundCheckerFormals BindCheckerActuals(const ModuleItem* item,
                                       const ModuleDecl* decl,
                                       const BoundActualScope& scope);

ActualsByFormal CheckerTreeActuals(const ModuleItem* item,
                                   const ModuleDecl* decl);

void ReportActualsOnlyACheckerTakes(const RtlirModuleInst& inst,
                                    const ModuleItem* item, DiagEngine& diag);

void SetCheckerConstantFormals(const ModuleDecl* decl,
                               const BoundCheckerFormals& bound,
                               const ScopeMap& scope, RtlirModule* mod);

void SetCheckerFreeVariables(const ModuleDecl* decl, RtlirModule* mod);

}  // namespace delta
