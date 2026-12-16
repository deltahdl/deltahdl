#include "simulator/dpi_c_type.h"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"

namespace delta {

namespace {

std::string SmallCType(DataTypeKind kind, bool is_unsigned) {
  switch (kind) {
    case DataTypeKind::kBit:
      return "svBit";
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
      return "svLogic";
    default:
      return DpiCTypeOfBasicType(kind, is_unsigned);
  }
}

bool IsPackedArray(const DpiArg& formal) {
  switch (formal.type) {
    case DataTypeKind::kBit:
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
      return formal.is_packed_array || formal.width > 1;
    case DataTypeKind::kInteger:
    case DataTypeKind::kTime:
      return true;
    default:
      return false;
  }
}

uint32_t PackedWidth(const DpiArg& formal) {
  switch (formal.type) {
    case DataTypeKind::kInteger:
      return 32;
    case DataTypeKind::kTime:
      return 64;
    default:
      return formal.width;
  }
}

std::size_t SmallCTypeBytes(DataTypeKind kind) {
  switch (kind) {
    case DataTypeKind::kByte:
    case DataTypeKind::kBit:
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
      return 1;
    case DataTypeKind::kShortint:
      return sizeof(short int);
    case DataTypeKind::kInt:
      return sizeof(int);
    case DataTypeKind::kLongint:
      return sizeof(long long);
    case DataTypeKind::kReal:
    case DataTypeKind::kRealtime:
      return sizeof(double);
    case DataTypeKind::kShortreal:
      return sizeof(float);
    case DataTypeKind::kChandle:
    case DataTypeKind::kString:
      return sizeof(void*);
    default:
      return 0;
  }
}

}  // namespace

bool DpiTypeIsSmall(DataTypeKind kind) {
  return !SmallCType(kind, false).empty();
}

std::string_view DpiCTypeOfHandleArgument() {
  return "const svOpenArrayHandle";
}

std::string DpiCTypeOfFormal(const DpiArg& formal, bool open_array) {
  if (open_array) return std::string(DpiCTypeOfHandleArgument());
  const bool kInput = formal.direction == Direction::kInput;
  if (IsPackedArray(formal)) {
    const std::string kChunk = DpiCanonicalElementType(formal.type);
    if (kChunk.empty()) return "";
    return (kInput ? "const " : "") + kChunk + "*";
  }
  if ((formal.type == DataTypeKind::kStruct ||
       formal.type == DataTypeKind::kUnion) &&
      !formal.type_name.empty()) {
    return (kInput ? "const " : "") + std::string(formal.type_name) + "*";
  }
  const std::string kSmall = SmallCType(formal.type, formal.is_unsigned);
  if (kSmall.empty()) return "";
  if (!kInput) return kSmall + "*";
  return kSmall.starts_with("const ") ? kSmall : "const " + kSmall;
}

std::size_t DpiCElementBytes(const DpiArg& formal) {
  if (IsPackedArray(formal)) {
    const std::size_t kChunk = formal.type == DataTypeKind::kBit
                                   ? sizeof(SvBitVecVal)
                                   : sizeof(SvLogicVecVal);
    return DpiCanonicalWordCount(PackedWidth(formal)) * kChunk;
  }
  return SmallCTypeBytes(formal.type);
}

std::string DpiCanonicalElementType(DataTypeKind kind) {
  switch (kind) {
    case DataTypeKind::kBit:
      return "svBitVecVal";
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
    case DataTypeKind::kInteger:
    case DataTypeKind::kTime:
      return "svLogicVecVal";
    default:
      return "";
  }
}

std::string DpiCTypeOfBasicType(DataTypeKind kind, bool is_unsigned) {
  switch (kind) {
    case DataTypeKind::kByte:
      return is_unsigned ? "unsigned char" : "char";
    case DataTypeKind::kShortint:
      return is_unsigned ? "unsigned short" : "short int";
    case DataTypeKind::kInt:
      return is_unsigned ? "unsigned int" : "int";
    case DataTypeKind::kLongint:
      return is_unsigned ? "unsigned long long" : "long long";
    case DataTypeKind::kReal:
    case DataTypeKind::kRealtime:
      return "double";
    case DataTypeKind::kShortreal:
      return "float";
    case DataTypeKind::kChandle:
      return "void*";
    case DataTypeKind::kString:
      return "const char*";
    case DataTypeKind::kBit:
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
      return "unsigned char";
    default:
      return "";
  }
}

DpiCLayerType DpiCLayerTypeOfFormal(const DpiArg& formal, bool open_array) {
  if (open_array) return DpiCLayerType::kOpenArrayHandle;
  if (IsPackedArray(formal)) return DpiCLayerType::kCanonicalElement;
  if (DpiTypeIsSmall(formal.type)) return DpiCLayerType::kBasic;
  return DpiCLayerType::kNone;
}

DpiPassingMode DpiPassingModeOfFormal(const DpiArg& formal, bool open_array) {
  if (open_array) return DpiPassingMode::kByHandle;
  if (formal.direction == Direction::kInput && !IsPackedArray(formal) &&
      !formal.has_unpacked_dimensions && DpiTypeIsSmall(formal.type)) {
    return DpiPassingMode::kByValue;
  }
  return DpiPassingMode::kByReference;
}

bool DpiFormalIsPassedByValue(const DpiArg& formal, bool open_array) {
  return DpiPassingModeOfFormal(formal, open_array) == DpiPassingMode::kByValue;
}

std::string DpiCTypeOfResult(DataTypeKind kind) {
  if (kind == DataTypeKind::kVoid) return "void";
  return SmallCType(kind, false);
}

bool DpiTypeMayBeAResult(DataTypeKind kind) {
  return kind == DataTypeKind::kVoid || DpiTypeIsSmall(kind);
}

}  // namespace delta
