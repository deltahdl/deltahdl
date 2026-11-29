#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_type.h"

using namespace delta;

namespace {

DpiArg Formal(const char* name, DataTypeKind type, Direction direction,
              uint32_t width = 0) {
  DpiArg formal;
  formal.name = name;
  formal.type = type;
  formal.direction = direction;
  formal.width = width;
  return formal;
}

TEST(DpiCallsFromC, AnExportHasTheHeaderAnImportWithTheSameListHas) {
  const std::vector<DpiArg> kFormals = {
      Formal("a", DataTypeKind::kInt, Direction::kInput),
      Formal("b", DataTypeKind::kBit, Direction::kOutput, 8),
      Formal("c", DataTypeKind::kLogic, Direction::kInput, 40)};
  EXPECT_EQ(DpiCFunctionHeader("f", DataTypeKind::kInt, kFormals),
            "int f(const int a, svBitVecVal* b, const svLogicVecVal* c)");
  EXPECT_EQ(
      DpiCHeaderOfExportedSubroutine("f", DataTypeKind::kInt, kFormals, false),
      DpiCFunctionHeader("f", DataTypeKind::kInt, kFormals));
  EXPECT_EQ(DpiCHeaderOfExportedSubroutine("g", DataTypeKind::kVoid, {}, false),
            "void g()");
  EXPECT_EQ(DpiCFunctionHeader("g", DataTypeKind::kVoid, {}), "void g()");
}

TEST(DpiCallsFromC, AnExportedTaskReturnsAnInt) {
  const std::vector<DpiArg> kFormals = {
      Formal("a", DataTypeKind::kInt, Direction::kInput)};
  EXPECT_EQ(
      DpiCHeaderOfExportedSubroutine("t", DataTypeKind::kVoid, kFormals, true),
      "int t(const int a)");
  EXPECT_EQ(DpiCTypeOfExportedTaskResult(), "int");
}

TEST(DpiCallsFromC, AnExportCannotHaveAnOpenArrayFormal) {
  EXPECT_FALSE(DpiExportFormalMayBeAnOpenArray());
  EXPECT_TRUE(DpiExportFormalMayHaveType(DataTypeKind::kInt));
  EXPECT_TRUE(DpiExportFormalMayHaveType(DataTypeKind::kBit));
  EXPECT_TRUE(DpiExportFormalMayHaveType(DataTypeKind::kString));
  EXPECT_FALSE(DpiExportFormalMayHaveType(DataTypeKind::kEvent));
}

TEST(DpiCallsFromC, TheCallerAllocatesAnActualPassedByReference) {
  EXPECT_EQ(DpiSideAllocatingActualOfExportCall(), DpiMemorySide::kC);
  EXPECT_EQ(DpiRepresentationOfFormal(
                Formal("b", DataTypeKind::kBit, Direction::kOutput, 8)),
            DpiRepresentation::kCanonical);
}

}  // namespace
