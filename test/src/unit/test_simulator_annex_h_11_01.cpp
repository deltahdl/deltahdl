#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

DpiArg Formal(const char* name, DataTypeKind type, bool is_unsigned,
              uint32_t width = 0) {
  DpiArg formal;
  formal.name = name;
  formal.type = type;
  formal.direction = Direction::kInput;
  formal.is_unsigned = is_unsigned;
  formal.width = width;
  return formal;
}

TEST(DpiTwoStateArguments, F7ReceivesTwoIntsAndACanonicalVector) {
  DpiRuntime rt;
  DpiRtFunction f7;
  f7.sv_name = "f7";
  f7.c_name = "f7";
  f7.return_type = DataTypeKind::kVoid;
  f7.args = {Formal("fbv1", DataTypeKind::kInt, true),
             Formal("fbv2", DataTypeKind::kInt, true),
             Formal("fbv3", DataTypeKind::kBit, true, 33)};
  static uint32_t s_fbv1 = 0;
  static uint32_t s_fbv2 = 0;
  static std::vector<SvLogicVecVal> s_fbv3;
  f7.impl = [](const std::vector<DpiArgValue>& args) -> DpiArgValue {
    s_fbv1 = static_cast<uint32_t>(args[0].AsInt());
    s_fbv2 = static_cast<uint32_t>(args[1].AsInt());
    s_fbv3 = args[2].AsLogicVecWords();
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(f7);

  const DpiArgValue kAbv1 = DpiArgValue::FromInt(-1);
  const DpiArgValue kAbv2 = DpiArgValue::FromInt(0x2ABCDEF0);
  const DpiArgValue kAbv3 = DpiArgValue::FromLogicVecWords(
      {SvLogicVecVal{0x80000001u, 0}, SvLogicVecVal{1u, 0}}, 33,
      DataTypeKind::kBit);
  rt.CallImport("f7", {kAbv1, kAbv2, kAbv3});
  EXPECT_EQ(s_fbv1, 0xFFFFFFFFu);
  EXPECT_EQ(s_fbv2, 0x2ABCDEF0u);
  ASSERT_EQ(s_fbv3.size(), DpiCanonicalWordCount(33));
  EXPECT_EQ(s_fbv3[0].aval, 0x80000001u);
  EXPECT_EQ(s_fbv3[1].aval, 1u);
}

}  // namespace
