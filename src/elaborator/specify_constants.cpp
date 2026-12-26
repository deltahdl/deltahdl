#include "elaborator/specify_constants.h"

#include <cstdint>
#include <optional>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/rtlir.h"
#include "elaborator/specparam_values.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

SpecifyConstants::SpecifyConstants(const ModuleDecl& mod,
                                   const TypedefMap& typedefs, Arena& arena)
    : registered_(&specparams_) {
  RecordSpecparams(mod.items, specparams_, arena);
  ResolveSpecparams(specparams_, {}, typedefs);
  for (const RtlirParamDecl& specparam : specparams_.specparams) {
    if (!specparam.is_resolved) continue;
    BindDeclaredConstant(scope_, specparam.name, specparam.resolved_value);
  }
}

SpecifyConstants::SpecifyConstants(const RtlirModule& instance,
                                   const ScopeMap& constants)
    : registered_(&instance), scope_(constants) {}

std::optional<int64_t> SpecifyConstants::Value(const Expr* expr) const {
  return ConstEvalInt(expr, scope_);
}

bool SpecifyConstants::IsNegative(const Expr* expr) const {
  const Expr* selected =
      expr->kind == ExprKind::kMinTypMax ? SelectMinTypMaxMember(expr) : expr;
  if (IsRealConstant(selected)) {
    return ConstEvalReal(selected, scope_).value_or(0.0) < 0.0;
  }
  const std::optional<ConstVal> kFolded = ConstEvalFull(selected, scope_);
  return kFolded && kFolded->is_signed && kFolded->value < 0;
}

}  // namespace delta
