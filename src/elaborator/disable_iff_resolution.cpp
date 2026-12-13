#include "elaborator/disable_iff_resolution.h"

#include <vector>

#include "common/diagnostic.h"
#include "elaborator/elaborator.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

void CheckDefaultDisableInScope(const std::vector<ModuleItem*>& items,
                                DiagEngine& diag);

void CheckGenerateItemScopes(const ModuleItem* item, DiagEngine& diag) {
  switch (item->kind) {
    case ModuleItemKind::kGenerateIf:
      CheckDefaultDisableInScope(item->gen_body, diag);
      if (item->gen_else) CheckGenerateItemScopes(item->gen_else, diag);
      break;
    case ModuleItemKind::kGenerateFor:
      CheckDefaultDisableInScope(item->gen_body, diag);
      break;
    case ModuleItemKind::kGenerateCase:
      for (const auto& ci : item->gen_case_items)
        CheckDefaultDisableInScope(ci.body, diag);
      break;
    default:
      break;
  }
}

void CheckDefaultDisableInScope(const std::vector<ModuleItem*>& items,
                                DiagEngine& diag) {
  int count = 0;
  for (const auto* item : items) {
    if (item->kind != ModuleItemKind::kDefaultDisableIff) continue;
    if (++count == 2) {
      diag.Error(item->loc,
                 "only one default disable iff declaration is allowed per "
                 "scope",
                 Subclause("16.15"));
    }
  }
  for (const auto* item : items) CheckGenerateItemScopes(item, diag);
}

}  // namespace

void Elaborator::ValidateDuplicateDefaultDisableIff(const ModuleDecl* decl) {
  CheckDefaultDisableInScope(decl->items, diag_);
}

Expr* DeclaredDefaultDisableIff(const std::vector<ModuleItem*>& items) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kDefaultDisableIff) {
      return item->init_expr;
    }
  }
  return nullptr;
}

}  // namespace delta
