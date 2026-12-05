#include <gtest/gtest.h>

#include <vector>

#include "fixture_vpi_run.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

std::vector<PLI_INT32>& ArrayRead() {
  static std::vector<PLI_INT32> read;
  return read;
}

PLI_INT32 ReadThenWriteArray(PLI_BYTE8*) {
  vpiHandle arr = vpi_handle_by_name(VpiText("top.arr"), nullptr);
  PLI_INT32 buf[4] = {0, 0, 0, 0};
  PLI_INT32 index = 0;
  s_vpi_arrayvalue av = {};
  av.format = vpiIntVal;
  av.flags = vpiUserAllocFlag;
  av.value.integers = buf;
  vpi_get_value_array(arr, &av, &index, 4);
  ArrayRead().assign(buf, buf + 4);
  for (int i = 0; i < 4; ++i) buf[i] = 50 + i;
  av.flags = 0;
  vpi_put_value_array(arr, &av, &index, 4);
  return 0;
}

class ValueArraysOfARun : public VpiDesignRun {};

TEST_F(ValueArraysOfARun, ARunsArrayIsReadAndWrittenWhole) {
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$array_io");
  data.calltf = &ReadThenWriteArray;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
  Run("module top; int arr[4] = '{1, 2, 3, 4}; int seen;\n"
      "  initial begin #1 $array_io; seen = arr[2]; end\n"
      "endmodule\n");
  EXPECT_EQ(ArrayRead(), (std::vector<PLI_INT32>{1, 2, 3, 4}));
  s_vpi_value value = {};
  value.format = vpiIntVal;
  vpi_get_value(By("top.seen"), &value);
  EXPECT_EQ(value.value.integer, 52);
}

std::vector<PLI_INT32>& MatrixRead() {
  static std::vector<PLI_INT32> read;
  return read;
}

PLI_INT32 ReadMatrix(PLI_BYTE8*) {
  vpiHandle m = vpi_handle_by_name(VpiText("top.m"), nullptr);
  PLI_INT32 buf[4] = {0, 0, 0, 0};
  PLI_INT32 index[2] = {0, 1};
  s_vpi_arrayvalue av = {};
  av.format = vpiIntVal;
  av.flags = vpiUserAllocFlag;
  av.value.integers = buf;
  vpi_get_value_array(m, &av, index, 4);
  MatrixRead().assign(buf, buf + 4);
  return 0;
}

TEST_F(ValueArraysOfARun, ARunsTwoDimensionalArrayIsReadAcrossItsSubarrays) {
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$matrix_read");
  data.calltf = &ReadMatrix;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
  Run("module top; typedef logic [7:0] b_t;\n"
      "  b_t m [0:1][0:2] = '{'{1, 2, 3}, '{4, 5, 6}};\n"
      "  initial #1 $matrix_read;\n"
      "endmodule\n");
  EXPECT_EQ(MatrixRead(), (std::vector<PLI_INT32>{2, 3, 4, 5}));
}

bool& StringArrayRefused() {
  static bool refused = false;
  return refused;
}

PLI_INT32 ReadStringArray(PLI_BYTE8*) {
  vpiHandle s = vpi_handle_by_name(VpiText("top.s"), nullptr);
  PLI_INT32 sentinel[2] = {0, 0};
  PLI_INT32 index = 0;
  s_vpi_arrayvalue av = {};
  av.format = vpiIntVal;
  av.value.integers = sentinel;
  vpi_get_value_array(s, &av, &index, 2);
  s_vpi_error_info info = {};
  StringArrayRefused() =
      vpi_chk_error(&info) == vpiError && av.value.integers == nullptr;
  return 0;
}

TEST_F(ValueArraysOfARun, ARunsArrayOfStringsIsRefused) {
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$string_array_read");
  data.calltf = &ReadStringArray;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
  Run("module top; string s [2] = '{\"a\", \"bc\"};\n"
      "  initial #1 $string_array_read;\n"
      "endmodule\n");
  EXPECT_TRUE(StringArrayRefused());
}

using ArrayValueArms = decltype(s_vpi_arrayvalue::value);

class ElementValuesOfARun : public VpiDesignRun {
 protected:
  template <typename T>
  static std::vector<T> ReadTwo(const char* name, int format,
                                T* ArrayValueArms::* arm) {
    T buf[2] = {};
    PLI_INT32 index = 0;
    s_vpi_arrayvalue av = {};
    av.format = format;
    av.flags = vpiUserAllocFlag;
    av.value.*arm = buf;
    vpi_get_value_array(By(name), &av, &index, 2);
    return {buf[0], buf[1]};
  }
};

TEST_F(ElementValuesOfARun, ARealElementIsReadAsItsValue) {
  Run("module top;\n"
      "  real r[2];\n"
      "  shortreal s[2];\n"
      "  initial begin\n"
      "    r[0] = 1.0; r[1] = 2.5; s[0] = 1.0; s[1] = 2.5; $noop;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(ReadTwo("top.r", vpiRealVal, &ArrayValueArms::reals),
            (std::vector<double>{1.0, 2.5}));
  EXPECT_EQ(ReadTwo("top.s", vpiShortRealVal, &ArrayValueArms::shortreals),
            (std::vector<float>{1.0f, 2.5f}));
}

TEST_F(ElementValuesOfARun, ASignedElementKeepsItsSign) {
  Run("module top;\n"
      "  byte b[2] = '{-1, -2};\n"
      "  shortint h[2] = '{-1, -2};\n"
      "  initial $noop;\n"
      "endmodule\n");
  EXPECT_EQ(ReadTwo("top.b", vpiShortIntVal, &ArrayValueArms::shortints),
            (std::vector<PLI_INT16>{-1, -2}));
  EXPECT_EQ(ReadTwo("top.b", vpiIntVal, &ArrayValueArms::integers),
            (std::vector<PLI_INT32>{-1, -2}));
  EXPECT_EQ(ReadTwo("top.b", vpiLongIntVal, &ArrayValueArms::longints),
            (std::vector<PLI_INT64>{-1, -2}));
  EXPECT_EQ(ReadTwo("top.h", vpiLongIntVal, &ArrayValueArms::longints),
            (std::vector<PLI_INT64>{-1, -2}));
}

TEST_F(ElementValuesOfARun, AnIntegralElementIsReadAsARealOfItsValue) {
  Run("module top; logic [63:0] g[2] = '{123, 9}; initial $noop; endmodule\n");
  EXPECT_EQ(ReadTwo("top.g", vpiRealVal, &ArrayValueArms::reals),
            (std::vector<double>{123.0, 9.0}));
}

TEST_F(ElementValuesOfARun, AnUnknownBitOfAnElementReadsAsZero) {
  Run("module top;\n"
      "  logic [3:0] a[2] = '{4'b10x1, 4'bxxxx};\n"
      "  initial $noop;\n"
      "endmodule\n");
  EXPECT_EQ(ReadTwo("top.a", vpiIntVal, &ArrayValueArms::integers),
            (std::vector<PLI_INT32>{9, 0}));
}

}  // namespace
}  // namespace delta
