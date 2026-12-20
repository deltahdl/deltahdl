#include <algorithm>
#include <functional>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/type_ref_walks.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

void AdoptReferencedType(DataType& dt, const DataType& type) {
  dt.kind = type.kind;
  dt.is_signed = type.is_signed;
  dt.type_name = type.type_name;
  dt.scope_name = type.scope_name;
  dt.outer_scope_names = type.outer_scope_names;
  dt.type_params = type.type_params;
  dt.packed_dim_left = type.packed_dim_left;
  dt.packed_dim_right = type.packed_dim_right;
  dt.extra_packed_dims = type.extra_packed_dims;
  dt.enum_base_kind = type.enum_base_kind;
  dt.enum_members = type.enum_members;
  dt.enum_array_dims = type.enum_array_dims;
  dt.struct_members = type.struct_members;
  dt.is_packed = type.is_packed;
  dt.is_tagged = type.is_tagged;
  dt.is_soft = type.is_soft;
  dt.decl_loc = type.decl_loc;
  dt.type_ref_expr = nullptr;
}

void AdoptWholeType(DataType& dt, const DataType& type) {
  const bool kIsConst = dt.is_const;
  const Expr* written = dt.written_type_ref;
  dt = type;
  dt.is_const = kIsConst;
  dt.written_type_ref = written;
  dt.operand_dims_taken = false;
}

void TakeOperandDims(const std::vector<Expr*>& operand, DataType& type,
                     std::vector<Expr*>& dims) {
  if (operand.empty()) return;
  dims.insert(dims.end(), operand.begin(), operand.end());
  type.operand_dims_taken = true;
}

const Expr* TypeRefOperand(const Expr* written) {
  return written->kind == ExprKind::kTypeRef ? written->lhs : written;
}

static bool IsTypeRefArgument(const DataType& arg) {
  return arg.type_ref_expr != nullptr &&
         arg.type_ref_expr->kind == ExprKind::kTypeRef;
}

bool WritesTypeRefAmong(const std::vector<DataType>& args) {
  return std::ranges::any_of(args, [](const DataType& arg) {
    return IsTypeRefArgument(arg) || WritesTypeRefAmong(arg.type_params);
  });
}

bool WritesTypeRefArgument(const DataType& type) {
  return WritesTypeRefAmong(type.type_params);
}

void ResolveTypeRefArguments(std::vector<DataType>& args,
                             const std::function<void(DataType&)>& resolve) {
  for (DataType& arg : args) {
    if (IsTypeRefArgument(arg)) {
      const Expr& ref = *arg.type_ref_expr;
      DataType referenced;
      referenced.written_type_ref = referenced.type_ref_expr = ref.lhs;
      if (ref.type_value != nullptr) referenced = *ref.type_value;
      referenced.type_ref_use = TypeRefUse::kArgument;
      resolve(referenced);
      referenced.type_ref_use = TypeRefUse::kDeclared;
      referenced.param_arg_name = arg.param_arg_name;
      if (referenced.type_ref_expr == nullptr) arg = referenced;
    }
    ResolveTypeRefArguments(arg.type_params, resolve);
  }
}

void ResolveArgumentTypeRef(DataType& arg, SourceLoc loc,
                            const std::vector<ProceduralLocal>& locals,
                            const TypeRefResolver& resolve_outer) {
  std::vector<Expr*> taken_dims;
  ResolveLocalTypeRef(arg, taken_dims, loc, locals, resolve_outer);
  if (!taken_dims.empty()) arg.operand_unpacked_dims = std::move(taken_dims);
}

void ResolveLocalTypeRef(DataType& dt, std::vector<Expr*>& unpacked_dims,
                         SourceLoc loc,
                         const std::vector<ProceduralLocal>& locals,
                         const TypeRefResolver& resolve_outer) {
  ResolveTypeRefArguments(dt.type_params, [&](DataType& arg) {
    ResolveArgumentTypeRef(arg, loc, locals, resolve_outer);
  });
  if (dt.type_ref_expr == nullptr) return;
  const Expr* operand = TypeRefOperand(dt.type_ref_expr);
  auto local = std::find_if(
      locals.rbegin(), locals.rend(), [&](const ProceduralLocal& l) {
        return operand != nullptr && operand->kind == ExprKind::kIdentifier &&
               operand->scope_prefix.empty() && l.name == operand->text;
      });
  const std::vector<Expr*> kTaken = local == locals.rend()
                                        ? resolve_outer(dt, loc, locals)
                                        : *local->unpacked_dims;
  if (local != locals.rend()) AdoptWholeType(dt, *local->type);
  TakeOperandDims(kTaken, dt, unpacked_dims);
}

}  // namespace delta
