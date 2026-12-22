#include "elaborator/specify_constants.h"

#include <cstdint>
#include <optional>

#include "common/arena.h"
#include "elaborator/const_eval.h"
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

std::optional<int64_t> SpecifyConstants::Value(const Expr* expr) const {
  return ConstEvalInt(expr, scope_);
}

}  // namespace delta
