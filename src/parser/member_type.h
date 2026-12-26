#pragma once

#include "parser/ast_type.h"

namespace delta {

void ApplyMemberType(StructMember& member, const DataType& type);

DataType TypeOfMember(const StructMember& member);

}  // namespace delta
