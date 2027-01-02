#include "parser/member_type.h"

#include "parser/ast_type.h"

namespace delta {

void ApplyMemberType(StructMember& member, const DataType& type) {
  member.type_kind = type.kind;
  member.is_signed = type.is_signed;
  member.packed_dim_left = type.packed_dim_left;
  member.packed_dim_right = type.packed_dim_right;
  member.extra_packed_dims = type.extra_packed_dims;
  member.type_name = type.type_name;
  member.type_name_loc = type.name_loc;
  member.scope_name = type.scope_name;
  member.outer_scope_names = type.outer_scope_names;
  member.type_params = type.type_params;
  member.specialized_scopes = type.specialized_scopes;
  member.scope_param_assignment_written = type.scope_param_assignment_written;
  member.param_assignment_written = type.param_assignment_written;
}

DataType TypeOfMember(const StructMember& member) {
  if (member.nested_type != nullptr) return *member.nested_type;
  DataType type;
  type.kind = member.type_kind;
  type.is_signed = member.is_signed;
  type.packed_dim_left = member.packed_dim_left;
  type.packed_dim_right = member.packed_dim_right;
  type.extra_packed_dims = member.extra_packed_dims;
  type.type_name = member.type_name;
  type.scope_name = member.scope_name;
  type.outer_scope_names = member.outer_scope_names;
  type.type_params = member.type_params;
  type.specialized_scopes = member.specialized_scopes;
  type.scope_param_assignment_written = member.scope_param_assignment_written;
  type.param_assignment_written = member.param_assignment_written;
  return type;
}

}  // namespace delta
