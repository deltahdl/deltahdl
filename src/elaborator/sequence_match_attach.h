#pragma once

#include <cstdint>

namespace delta {

enum class SubroutineArgPassing : uint8_t {
  kByValueInput,
  kByRef,
  kByConstRef,
  kCopiedOut,
  kCopiedInOut,
};

bool IsArgPassingAllowedForAttachedCall(SubroutineArgPassing kind);

bool IsAutomaticArgUseAllowed(SubroutineArgPassing kind,
                              bool from_procedural_assertion, bool is_constant);

bool IsLocalVarArgPassingLegal(bool local_var_in_arg_expr,
                               SubroutineArgPassing kind);

bool IsByValueInputArgumentTypeAllowed(bool type_allowed_in_16_6);

}  // namespace delta
