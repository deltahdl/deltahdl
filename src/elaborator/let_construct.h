#pragma once

#include <cstdint>
#include <vector>

namespace delta {

struct DataType;
struct FunctionArg;

enum class LetFormalTypeKind : uint8_t {
  kUntyped,
  kEvent,
  kAssertionExpressionType,
  kForbidden,
};

bool IsLetFormalTypeAllowed(LetFormalTypeKind kind);

bool WritesLetFormalType(const DataType& type);

std::vector<const DataType*> LetFormalTypes(
    const std::vector<FunctionArg>& formals);

}  // namespace delta
