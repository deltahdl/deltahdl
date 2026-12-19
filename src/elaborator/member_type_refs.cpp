#include <vector>

#include "common/arena.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/type_ref_walks.h"
#include "parser/ast_type.h"

namespace delta {

static void TakeMemberType(StructMember& m, const DataType& type,
                           Arena& arena) {
  m.type_kind = type.kind;
  m.is_signed = type.is_signed;
  m.packed_dim_left = type.packed_dim_left;
  m.packed_dim_right = type.packed_dim_right;
  m.extra_packed_dims = type.extra_packed_dims;
  m.type_name = type.type_name;
  m.scope_name = type.scope_name;
  m.outer_scope_names = type.outer_scope_names;
  m.type_params = type.type_params;
  m.nested_type = arena.Create<DataType>(type);
}

static void ResolveMemberTypeRef(StructMember& m,
                                 const MemberTypeResolver& resolve,
                                 Arena& arena) {
  DataType type = *m.nested_type;
  const std::vector<Expr*> kTaken = resolve(type);
  if (type.type_ref_expr != nullptr) return;
  TakeOperandDims(kTaken, type, m.unpacked_dims);
  TakeMemberType(m, type, arena);
}

void ResolveMemberTypeRefs(DataType& dt, const MemberTypeResolver& resolve,
                           Arena& arena) {
  for (StructMember& m : dt.struct_members) {
    ResolveTypeRefIndexDims(
        m.unpacked_dims, [&](DataType& type) { resolve(type); }, arena);
    if (m.nested_type == nullptr) continue;
    if (m.nested_type->type_ref_expr != nullptr) {
      ResolveMemberTypeRef(m, resolve, arena);
    } else {
      ResolveMemberTypeRefs(const_cast<DataType&>(*m.nested_type), resolve,
                            arena);
    }
  }
}

}  // namespace delta
