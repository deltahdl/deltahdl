#pragma once

#include <string_view>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/type_eval.h"
#include "parser/ast_type.h"

namespace delta {

struct EnumReferenceScope {
  const TypedefMap& typedefs;
  const ScopeMap& constants;
  Arena& arena;
};

const std::vector<RtlirEnumMember>* EnumerationNamed(const RtlirModule& mod,
                                                     std::string_view key);

std::vector<RtlirEnumMember> MembersReferredTo(const RtlirModule& mod,
                                               const DataType& type,
                                               const EnumReferenceScope& scope);

bool SameEnumeration(const DataType& a, const DataType& b);

void NameReferencedEnumeration(RtlirModule& mod, std::string_view name,
                               const DataType& type,
                               const EnumReferenceScope& scope);

std::string_view RecordReferencedEnumeration(RtlirModule& mod,
                                             const DataType& type,
                                             const EnumReferenceScope& scope);

}  // namespace delta
