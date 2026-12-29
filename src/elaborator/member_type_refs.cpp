#include <vector>

#include "common/arena.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/type_name_paths.h"
#include "elaborator/type_ref_walks.h"
#include "parser/ast_type.h"

namespace delta {

static void ResolveMemberTypeRef(StructMember& m,
                                 const MemberTypeResolver& resolve,
                                 Arena& arena) {
  DataType type = *m.nested_type;
  const std::vector<Expr*> kTaken = resolve(type);
  if (type.type_ref_expr != nullptr) return;
  TakeOperandDims(kTaken, type, m.unpacked_dims);
  GiveMemberType(m, type, arena);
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
