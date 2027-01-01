#include "elaborator/expression_spelling.h"

#include <algorithm>
#include <format>
#include <functional>
#include <string>
#include <string_view>
#include <tuple>
#include <vector>

#include "common/source_loc.h"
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

static auto OwnWriting(const DataType& type) {
  const SourceLoc& at = type.decl_loc;
  return std::tie(type.kind, type.is_signed, type.type_name, type.scope_name,
                  type.outer_scope_names, type.modport_name,
                  type.param_arg_name, at.file_id, at.line, at.column);
}

static std::vector<const Expr*> ExpressionsOf(const DataType& type) {
  std::vector<const Expr*> written = {type.type_ref_expr, type.packed_dim_left,
                                      type.packed_dim_right};
  written.reserve(written.size() + 2 * type.extra_packed_dims.size());
  for (const auto& [kLeft, kRight] : type.extra_packed_dims) {
    written.push_back(kLeft);
    written.push_back(kRight);
  }
  return written;
}

bool SameWriting(const DataType& a, const DataType& b) {
  return OwnWriting(a) == OwnWriting(b) &&
         std::ranges::equal(ExpressionsOf(a), ExpressionsOf(b),
                            SameExpression) &&
         std::ranges::equal(a.type_params, b.type_params, SameWriting) &&
         std::ranges::equal(a.specialized_scopes, b.specialized_scopes,
                            SameWriting);
}

std::string_view FirstNameOnPath(const DataType& type) {
  if (!type.outer_scope_names.empty()) return type.outer_scope_names.front();
  return type.scope_name.empty() ? type.type_name : type.scope_name;
}

static bool AnyNameInExpression(
    const Expr* e, const std::function<bool(std::string_view)>& holds) {
  if (e == nullptr) return false;
  if (e->kind == ExprKind::kIdentifier)
    return holds(e->scope_prefix.empty() ? e->text : e->scope_prefix);
  if (e->type_value != nullptr && AnyNameIn(*e->type_value, holds)) return true;
  return std::ranges::any_of(OperandsOf(*e), [&holds](const Expr* operand) {
    return AnyNameInExpression(operand, holds);
  });
}

bool AnyNameIn(const DataType& type,
               const std::function<bool(std::string_view)>& holds) {
  const auto kHolds = [&holds](const DataType& part) {
    return AnyNameIn(part, holds);
  };
  return (type.kind == DataTypeKind::kNamed && holds(FirstNameOnPath(type))) ||
         std::ranges::any_of(ExpressionsOf(type),
                             [&holds](const Expr* e) {
                               return AnyNameInExpression(e, holds);
                             }) ||
         std::ranges::any_of(type.type_params, kHolds) ||
         std::ranges::any_of(type.specialized_scopes, kHolds);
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
