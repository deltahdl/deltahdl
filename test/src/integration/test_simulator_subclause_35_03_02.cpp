#include <gtest/gtest.h>

#include <vector>

#include "helpers_dpi_c_binding.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

void EmitThroughPointers(int* o, int* io) {
  *io += 3;
  *o = *io * 2;
}

DpiRtFunction EmitImport() {
  return CImport("sv_emit", DataTypeKind::kVoid,
                 {CFormal("o", DataTypeKind::kInt, Direction::kOutput),
                  CFormal("io", DataTypeKind::kInt, Direction::kInout)});
}

std::vector<DpiArgValue> EmitActuals() {
  return {DpiRuntime::UndeterminedOutputValue(DataTypeKind::kInt),
          DpiArgValue::FromInt(5)};
}

TEST(DpiForeignLayer, OutputsAgreeWhetherWrittenInAVectorOrThroughCPointers) {
  DpiRuntime vector_layer;
  DpiRtFunction by_vector = EmitImport();
  by_vector.arg_impl = [](std::vector<DpiArgValue>& args) -> DpiArgValue {
    args[1] = DpiArgValue::FromInt(args[1].AsInt() + 3);
    args[0] = DpiArgValue::FromInt(args[1].AsInt() * 2);
    return DpiArgValue::FromInt(0);
  };
  vector_layer.RegisterImport(by_vector);
  std::vector<DpiArgValue> via_vector = EmitActuals();
  vector_layer.CallImportWithArgs("sv_emit", via_vector);

  DpiCBinding pointer_layer;
  pointer_layer.dpi.RegisterImport(EmitImport());
  pointer_layer.Bind(
      {{"sv_emit", reinterpret_cast<void*>(&EmitThroughPointers)}},
      "subclause_35_03_02_write_back");
  ASSERT_TRUE(pointer_layer.diag.Diagnostics().empty());
  std::vector<DpiArgValue> via_pointers = EmitActuals();
  pointer_layer.Call("sv_emit", via_pointers);

  EXPECT_EQ(via_vector[0].AsInt(), 16);
  EXPECT_EQ(via_vector[1].AsInt(), 8);
  EXPECT_EQ(via_pointers[0].AsInt(), via_vector[0].AsInt());
  EXPECT_EQ(via_pointers[1].AsInt(), via_vector[1].AsInt());
}

}  // namespace
