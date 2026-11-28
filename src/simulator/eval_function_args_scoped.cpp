#include "simulator/eval_function_args_scoped.h"

#include <string>

#include "parser/ast_expr.h"

namespace delta {

std::string IdentifierLookupKey(const Expr* expr) {
  std::string key;
  AppendIdentifierScope(*expr, key);
  key += expr->text;
  return key;
}

std::string DeclaredKindsKey(const Expr* expr) {
  if (expr->scope_prefix == "$root") return std::string(expr->text);
  return IdentifierLookupKey(expr);
}

}  // namespace delta
