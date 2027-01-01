#pragma once

#include <string_view>
#include <utility>
#include <vector>

#include "common/types.h"
#include "elaborator/const_eval.h"

namespace delta {

class Arena;
struct ClassTypeInfo;

using ParamValues = std::vector<std::pair<std::string_view, Logic4Vec>>;

ScopeMap ConstantsOfDeclaration(const ClassTypeInfo& cls,
                                const ScopeMap& around);

ScopeMap ConstantsOfSpecialization(const ClassTypeInfo& spec,
                                   const ParamValues& values);

const ScopeMap& ConstantsAroundNestedClass(const ClassTypeInfo& outer,
                                           Arena& arena);

}  // namespace delta
