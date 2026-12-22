#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <type_traits>

#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_c_object.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_call.h"
#include "simulator/dpi_c_type.h"
#include "simulator/dpi_runtime.h"
#include "simulator/svdpi.h"
#include "simulator/svdpi_open_array.h"

using namespace delta;

namespace {

DpiArg Formal(DataTypeKind type, Direction direction, uint32_t width = 0) {
  DpiArg formal;
  formal.name = "a";
  formal.type = type;
  formal.direction = direction;
  formal.width = width;
  return formal;
}

TEST(DpiPassingByHandle, AnOpenArrayIsAHandleUnderEveryDirectionAndType) {
  for (const Direction kDirection :
       {Direction::kInput, Direction::kOutput, Direction::kInout}) {
    for (const DataTypeKind kType :
         {DataTypeKind::kInt, DataTypeKind::kBit, DataTypeKind::kStruct}) {
      const DpiArg kFormal = Formal(kType, kDirection, 8);
      EXPECT_EQ(DpiPassingModeOfFormal(kFormal, true),
                DpiPassingMode::kByHandle);
      EXPECT_EQ(DpiCTypeOfFormal(kFormal, true), DpiCTypeOfHandleArgument());
    }
  }
  EXPECT_EQ(DpiCTypeOfHandleArgument(), "const svOpenArrayHandle");
}

TEST(DpiPassingByHandle, TheHandleIsAGenericPointerReadThroughTheLibrary) {
  EXPECT_TRUE((std::is_same<svOpenArrayHandle, void*>::value));
  const SvOpenArrayDimRange kRanges[] = {{7, 0}, {3, 1}, {2, 5}};
  SvOpenArrayDesc desc;
  desc.data = nullptr;
  desc.n_dims = 3;
  desc.has_packed_part = 1;
  desc.ranges = kRanges;
  desc.elem_size = 0;
  const svOpenArrayHandle kHandle = &desc;
  EXPECT_TRUE(std::is_const<decltype(kHandle)>::value);
  EXPECT_EQ(svDimensions(kHandle), 3);
  EXPECT_EQ(svLow(kHandle, 1), 1);
  EXPECT_EQ(svHigh(kHandle, 1), 3);
  EXPECT_EQ(svLeft(kHandle, 2), 2);
  EXPECT_EQ(svRight(kHandle, 2), 5);
}

TEST(DpiPassingByHandle, TheCallHandsCTheHandleItself) {
  const DpiRtFunction kImport = CImport(
      "total", DataTypeKind::kInt,
      {OpenFormal(CFormal("a", DataTypeKind::kInt, Direction::kInput))});
  const std::string kSource = DpiCTrampolineSource({&kImport});
  EXPECT_NE(kSource.find("  *(int*)result = ((int (*)(void*))symbol)"
                         "(*(void**)args[0]);\n"),
            std::string::npos)
      << kSource;
}

}  // namespace
