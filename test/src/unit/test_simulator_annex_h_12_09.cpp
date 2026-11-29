#include <gtest/gtest.h>

#include <cstddef>
#include <vector>

#include "helpers_dpi_open_array_copy.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_type.h"
#include "simulator/svdpi.h"
#include "simulator/svdpi_open_array.h"

using namespace delta;

namespace {

struct TenOfMyType {
  std::vector<MyType> data = std::vector<MyType>(10);
  SvOpenArrayDimRange ranges[2] = {{0, 0}, {11, 20}};
  SvOpenArrayDesc desc;

  TenOfMyType() {
    desc.data = data.data();
    desc.n_dims = 2;
    desc.has_packed_part = 0;
    desc.ranges = ranges;
    desc.elem_size = sizeof(MyType);
  }

  svOpenArrayHandle Handle() { return &desc; }
};

TEST(DpiOpenArrayExample, BothOpenArrayFormalsAreHandles) {
  DpiArg in;
  in.name = "i";
  in.type = DataTypeKind::kStruct;
  in.type_name = "MyType";
  in.direction = Direction::kInput;
  DpiArg out = in;
  out.name = "o";
  out.direction = Direction::kOutput;
  EXPECT_EQ(DpiCTypeOfFormal(in, true), "const svOpenArrayHandle");
  EXPECT_EQ(DpiCTypeOfFormal(out, true), "const svOpenArrayHandle");
}

TEST(DpiOpenArrayExample, F1CopiesTheSourceIntoTheTarget) {
  TenOfMyType source;
  TenOfMyType target;
  for (int k = 0; k < 10; ++k)
    source.data[static_cast<std::size_t>(k)].i = 100 + k;
  EXPECT_EQ(svSize(source.Handle(), 1), 10);

  F1(source.Handle(), target.Handle());

  for (int k = 0; k < 10; ++k) {
    EXPECT_EQ(target.data[static_cast<std::size_t>(k)].i, 100 + k) << k;
  }
  auto* first = static_cast<MyType*>(svGetArrElemPtr1(target.Handle(), 11));
  ASSERT_NE(first, nullptr);
  EXPECT_EQ(first->i, 100);
}

TEST(DpiOpenArrayExample, DISABLED_ThePointerBranchRunsForArraysInCLayout) {
  TenOfMyType source;
  TenOfMyType target;
  EXPECT_EQ(svGetArrayPtr(source.Handle()),
            static_cast<void*>(source.data.data()));
  F1(source.Handle(), target.Handle());
  EXPECT_TRUE(g_copied_by_pointer_arithmetic);
}

TEST(DpiOpenArrayExample, AnArrayOutsideCLayoutIsNotAccessibleAsAWhole) {
  EXPECT_FALSE(DpiWholeArrayIsAccessible(false));
}

}  // namespace
