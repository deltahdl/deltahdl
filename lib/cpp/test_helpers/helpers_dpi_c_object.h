#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string_view>
#include <utility>
#include <vector>

#include "helpers_dpi_c_binding.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_call.h"

using namespace delta;

inline DpiArgValue CallInC(std::vector<DpiArg> formals,
                           std::vector<DpiArgValue>& args, DpiCTrampoline body,
                           DataTypeKind result = DataTypeKind::kVoid) {
  return CallDpiCFunction(
      DpiCFunction{std::move(formals), result, nullptr, body}, args);
}

inline DpiArg PackedFormal(DataTypeKind type, uint32_t width) {
  DpiArg formal = CFormal("v", type, Direction::kInout, width);
  formal.is_packed_array = true;
  return formal;
}

inline DpiArg SizedFormal(DpiArg element, std::vector<SvActualDimension> dims) {
  element.has_unpacked_dimensions = true;
  element.unpacked_dims = std::move(dims);
  return element;
}

inline DpiArg OpenFormal(DpiArg element) {
  element.has_unpacked_dimensions = true;
  element.is_open_array = true;
  return element;
}

inline DpiArg StructFormal(std::string_view name, std::vector<DpiArg> members) {
  DpiArg formal = CFormal(name, DataTypeKind::kStruct, Direction::kInout);
  formal.members = std::move(members);
  return formal;
}

inline DpiArgValue WholeValue(DataTypeKind type,
                              std::vector<DpiArgValue> elements,
                              std::vector<DpiArrayRange> ranges = {}) {
  DpiArgValue whole;
  whole.type = type;
  whole.elements = std::move(elements);
  whole.ranges = std::move(ranges);
  return whole;
}

inline void ExpectCanonicalWords(const DpiArgValue& value,
                                 const std::vector<SvLogicVecVal>& expected) {
  const std::vector<SvLogicVecVal>& words = value.AsLogicVecWords();
  ASSERT_EQ(words.size(), expected.size());
  for (std::size_t i = 0; i < words.size(); ++i) {
    EXPECT_EQ(words[i].aval, expected[i].aval) << "aval of word " << i;
    EXPECT_EQ(words[i].bval, expected[i].bval) << "bval of word " << i;
  }
}
