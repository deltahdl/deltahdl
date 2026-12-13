#pragma once

#include <cstdint>

namespace delta {

class DiagEngine;
struct ModuleItem;

bool IsTypedFormalAllowedAsMatchItemLvalue(bool is_local_var_formal);

enum class SequenceFormalIntegralType : uint8_t {
  kShortint,
  kInt,
  kLongint,
  kOtherIntegral,
};

bool IsDelayOrRepetitionIndexTypeAllowed(SequenceFormalIntegralType t);

void CheckTypedFormalReferences(const ModuleItem* decl, DiagEngine& diag);

}  // namespace delta
