#include "elaborator/expression_spelling.h"

#include <algorithm>
#include <format>
#include <string>
#include <tuple>
#include <vector>

#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

auto OwnSpelling(const Expr& e) {
  return std::tuple_cat(
      std::tie(e.kind, e.op, e.text, e.scope_prefix, e.callee, e.has_arg_list,
               e.arg_names, e.is_part_select_plus, e.is_part_select_minus,
               e.is_scope_resolution),
      std::make_tuple(e.args.size(), e.elements.size()));
}

std::vector<const Expr*> OperandsOf(const Expr& e) {
  std::vector<const Expr*> operands = {
      e.lhs,   e.rhs,       e.condition, e.true_expr,    e.false_expr,  e.base,
      e.index, e.index_end, e.with_expr, e.repeat_count, e.stream_range};
  operands.insert(operands.end(), e.args.begin(), e.args.end());
  operands.insert(operands.end(), e.elements.begin(), e.elements.end());
  operands.insert(operands.end(), e.pattern_keys.begin(), e.pattern_keys.end());
  return operands;
}

bool SameType(const DataType* a, const DataType* b) {
  if (a == nullptr || b == nullptr) return a == b;
  return TypesMatch(*a, *b);
}

}  // namespace

bool SameExpression(const Expr* a, const Expr* b) {
  if (a == nullptr || b == nullptr) return a == b;
  if (OwnSpelling(*a) != OwnSpelling(*b)) return false;
  return SameType(a->type_value, b->type_value) &&
         std::ranges::equal(OperandsOf(*a), OperandsOf(*b), SameExpression);
}

std::string Spelling(const Expr& name) {
  if (name.kind == ExprKind::kSelect) {
    return std::format("{}[{}]", Spelling(*name.base), Spelling(*name.index));
  }
  if (name.kind == ExprKind::kCall) return Spelling(*name.lhs) + "()";
  if (name.kind == ExprKind::kTernary) {
    return std::format("({} ? {} : {})", Spelling(*name.condition),
                       Spelling(*name.true_expr), Spelling(*name.false_expr));
  }
  if (name.kind != ExprKind::kMemberAccess) return std::string(name.text);
  return std::format("{}{}{}", Spelling(*name.lhs),
                     name.is_scope_resolution ? "::" : ".", name.rhs->text);
}

}  // namespace delta
