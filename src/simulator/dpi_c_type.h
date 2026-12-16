#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"

namespace delta {

std::string DpiCTypeOfFormal(const DpiArg& formal, bool open_array);

bool DpiTypeIsSmall(DataTypeKind kind);

enum class DpiPassingMode : uint8_t { kByValue, kByReference, kByHandle };

DpiPassingMode DpiPassingModeOfFormal(const DpiArg& formal, bool open_array);

bool DpiTypeMayBeAResult(DataTypeKind kind);

bool DpiFormalIsPassedByValue(const DpiArg& formal, bool open_array);

std::string DpiCTypeOfResult(DataTypeKind kind);

std::string_view DpiCTypeOfHandleArgument();

enum class DpiCLayerType : uint8_t {
  kBasic,
  kCanonicalElement,
  kOpenArrayHandle,
  kNone
};

DpiCLayerType DpiCLayerTypeOfFormal(const DpiArg& formal, bool open_array);

std::string DpiCTypeOfBasicType(DataTypeKind kind, bool is_unsigned);

std::size_t DpiCElementBytes(const DpiArg& formal);

std::string DpiCanonicalElementType(DataTypeKind kind);

}  // namespace delta
