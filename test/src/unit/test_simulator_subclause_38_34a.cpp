#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <utility>
#include <vector>

#include "helpers_vpi_put_run.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

using PutsOfARun = VpiPutRun;

constexpr const char* kDelayedPut =
    "module top; timeunit 1ns; timeprecision 1ns; int v, v_at3, v_at5;\n"
    "  initial begin #1 $put; #2 v_at3 = v; #2 v_at5 = v; end\n"
    "endmodule\n";

vpiHandle NamedHandle(const char* name) {
  return vpi_handle_by_name(VpiText(name), nullptr);
}

PLI_INT32 ErrorOfPut(const char* name, s_vpi_value value, int flags,
                     s_vpi_time* time = nullptr) {
  vpi_put_value(NamedHandle(name), &value, time, flags);
  const PLI_INT32 kError = vpi_chk_error(nullptr);
  return kError;
}

std::string BitsOf(const char* name) {
  s_vpi_value value = {};
  value.format = vpiBinStrVal;
  vpi_get_value(NamedHandle(name), &value);
  return value.value.str;
}

using Words = std::vector<std::pair<PLI_UINT32, PLI_UINT32>>;

Words WordsOf(const char* name, int count) {
  s_vpi_value value = {};
  value.format = vpiVectorVal;
  vpi_get_value(NamedHandle(name), &value);
  Words words;
  words.reserve(static_cast<std::size_t>(count));
  for (int i = 0; i < count; ++i) {
    words.emplace_back(value.value.vector[i].aval, value.value.vector[i].bval);
  }
  return words;
}

s_vpi_value StringValue(PLI_INT32 format, const char* text) {
  s_vpi_value value = {};
  value.format = format;
  value.value.str = VpiText(text);
  return value;
}

PLI_INT32 returned_type = -1;
PLI_INT32 returned_scheduled = -1;

TEST_F(PutsOfARun, AnInertialPutWithReturnEventReturnsItsScheduledEvent) {
  returned_type = -1;
  returned_scheduled = -1;
  Putter() = [] {
    vpiHandle event = PutInt("top.v", 12, vpiInertialDelay + vpiReturnEvent, 3);
    returned_type = vpi_get(vpiType, event);
    returned_scheduled = vpi_get(vpiScheduled, event);
  };
  Run(kDelayedPut);
  EXPECT_EQ(returned_type, vpiSchedEvent);
  EXPECT_EQ(returned_scheduled, 1);
  EXPECT_EQ(IntOf("top.v_at3"), 0);
  EXPECT_EQ(IntOf("top.v_at5"), 12);
}

bool returned_null = false;

TEST_F(PutsOfARun, ADelayedPutWithoutReturnEventReturnsNull) {
  returned_null = false;
  Putter() = [] {
    returned_null = PutInt("top.v", 6, vpiTransportDelay, 3) == nullptr;
  };
  Run(kDelayedPut);
  EXPECT_TRUE(returned_null);
  EXPECT_EQ(IntOf("top.v_at5"), 6);
}

TEST_F(PutsOfARun, AHighTimeWordAloneMakesTheDelay) {
  returned_scheduled = -1;
  Putter() = [] {
    s_vpi_time high = {};
    high.type = vpiSimTime;
    high.high = 1;
    vpiHandle event =
        PutIntAt("top.v", 4, vpiInertialDelay + vpiReturnEvent, &high);
    returned_scheduled = vpi_get(vpiScheduled, event);
  };
  Run(kDelayedPut);
  EXPECT_EQ(returned_scheduled, 1);
  EXPECT_EQ(IntOf("top.v_at5"), 0);
}

PLI_INT32 cancel_error = -1;

TEST_F(PutsOfARun, ACancelReturnsNullWithNoError) {
  returned_null = false;
  cancel_error = -1;
  Putter() = [] {
    vpiHandle event = PutInt("top.v", 7, vpiTransportDelay + vpiReturnEvent, 2);
    returned_null =
        vpi_put_value(event, nullptr, nullptr, vpiCancelEvent) == nullptr;
    cancel_error = vpi_chk_error(nullptr);
  };
  Run(kDelayedPut);
  EXPECT_TRUE(returned_null);
  EXPECT_EQ(cancel_error, 0);
  EXPECT_EQ(IntOf("top.v_at5"), 0);
}

TEST_F(PutsOfARun, AForcedVariableHoldsAgainstALaterAssignment) {
  Putter() = [] { PutInt("top.v", 42, vpiForceFlag); };
  Run("module top; int v, v_at3;\n"
      "  initial begin #1 $put; #1 v = 1; #1 v_at3 = v; end\n"
      "endmodule\n");
  EXPECT_EQ(IntOf("top.v_at3"), 42);
}

std::vector<int> read_at_release;

TEST_F(PutsOfARun, AReleasedVariableKeepsItsForcedValueUntilAssigned) {
  read_at_release.clear();
  Putter() = [] {
    static int calls = 0;
    if (calls++ % 2 == 0) {
      PutInt("top.v", 9, vpiForceFlag);
      return;
    }
    s_vpi_value out = {};
    out.format = vpiIntVal;
    vpi_put_value(NamedHandle("top.v"), &out, nullptr, vpiReleaseFlag);
    read_at_release.push_back(out.value.integer);
    read_at_release.push_back(IntOf("top.v"));
  };
  Run("module top; int v = 3, v_at4;\n"
      "  initial begin #1 $put; #1 $put; #1 v = 5; #1 v_at4 = v; end\n"
      "endmodule\n");
  EXPECT_EQ(read_at_release, (std::vector<int>{9, 9}));
  EXPECT_EQ(IntOf("top.v_at4"), 5);
}

TEST_F(PutsOfARun, APutToANamedEventReturnsNullAndTriggersIt) {
  returned_null = false;
  Putter() = [] {
    returned_null = vpi_put_value(NamedHandle("top.e"), nullptr, nullptr,
                                  vpiNoDelay) == nullptr;
  };
  Run("module top; event e; int woke;\n"
      "  initial begin @e; woke = 1; end\n"
      "  initial #1 $put;\n"
      "endmodule\n");
  EXPECT_TRUE(returned_null);
  EXPECT_EQ(IntOf("top.woke"), 1);
}

TEST_F(PutsOfARun, AStringIsRefusedForARealVariableAndTakenForAnIntegralOne) {
  Run("module top; real r = 1.5; logic [15:0] i; endmodule\n");
  const s_vpi_value kHi = StringValue(vpiStringVal, "hi");
  EXPECT_EQ(ErrorOfPut("top.r", kHi, vpiNoDelay), vpiError);
  s_vpi_value real = {};
  real.format = vpiRealVal;
  vpi_get_value(NamedHandle("top.r"), &real);
  EXPECT_DOUBLE_EQ(real.value.real, 1.5);
  EXPECT_EQ(ErrorOfPut("top.i", kHi, vpiNoDelay), 0);
  EXPECT_EQ(IntOf("top.i"), 0x6869);
}

TEST_F(PutsOfARun, AStrengthIsRefusedForAVectorVariableAndTakenForAScalar) {
  Run("module top; logic [31:0] w = 0; logic s = 0; endmodule\n");
  s_vpi_strengthval strength = {vpi1, vpiStrongDrive, vpiStrongDrive};
  s_vpi_value value = {};
  value.format = vpiStrengthVal;
  value.value.strength = &strength;
  EXPECT_EQ(ErrorOfPut("top.w", value, vpiNoDelay), vpiError);
  EXPECT_EQ(IntOf("top.w"), 0);
  EXPECT_EQ(ErrorOfPut("top.s", value, vpiNoDelay), 0);
  EXPECT_EQ(BitsOf("top.s"), "1");
}

std::vector<PLI_INT32> udp_put_errors;

TEST_F(PutsOfARun, ASequentialUdpRefusesEveryDelayModeButNoDelay) {
  udp_put_errors.clear();
  Putter() = [] {
    vpiHandle latch = Named(vpiPrimitive, By("top"), "u1");
    s_vpi_value one = {};
    one.format = vpiScalarVal;
    one.value.scalar = vpi1;
    s_vpi_time later = {};
    later.type = vpiSimTime;
    later.low = 1;
    for (const int kMode : {vpiPureTransportDelay, vpiInertialDelay}) {
      vpi_put_value(latch, &one, &later, kMode);
      const PLI_INT32 kError = vpi_chk_error(nullptr);
      udp_put_errors.push_back(kError);
    }
  };
  Run("primitive latch_udp(q, d, en);\n"
      "  output reg q; input d, en;\n"
      "  initial q = 0;\n"
      "  table\n"
      "    0 1 : ? : 0;\n"
      "    1 1 : ? : 1;\n"
      "    ? 0 : ? : -;\n"
      "  endtable\n"
      "endprimitive\n"
      "module top; wire q; logic d = 0, en = 0, q_at4;\n"
      "  latch_udp u1(q, d, en);\n"
      "  initial begin #1 en = 1; #1 en = 0; $put; #2 q_at4 = q; end\n"
      "endmodule\n");
  EXPECT_EQ(udp_put_errors, (std::vector<PLI_INT32>{vpiError, vpiError}));
  EXPECT_EQ(BitsOf("top.q_at4"), "0");
  vpiHandle latch = Named(vpiPrimitive, By("top"), "u1");
  ASSERT_NE(latch, nullptr);
  s_vpi_value one = {};
  one.format = vpiScalarVal;
  one.value.scalar = vpi1;
  vpi_put_value(latch, &one, nullptr, vpiNoDelay);
  const PLI_INT32 kError = vpi_chk_error(nullptr);
  EXPECT_EQ(kError, 0);
  EXPECT_EQ(BitsOf("top.q"), "1");
}

TEST_F(PutsOfARun, ABinaryStringSetsEachBitXAndZIncluded) {
  Run("module top; logic [3:0] b; endmodule\n");
  EXPECT_EQ(ErrorOfPut("top.b", StringValue(vpiBinStrVal, "1x0z"), vpiNoDelay),
            0);
  EXPECT_EQ(BitsOf("top.b"), "1x0z");
}

TEST_F(PutsOfARun, AnOctalStringSetsThreeBitsPerDigit) {
  Run("module top; logic [8:0] o; endmodule\n");
  ErrorOfPut("top.o", StringValue(vpiOctStrVal, "751"), vpiNoDelay);
  EXPECT_EQ(BitsOf("top.o"), "111101001");
}

TEST_F(PutsOfARun, AHexStringSetsFourBitsPerDigit) {
  Run("module top; logic [31:0] h; endmodule\n");
  ErrorOfPut("top.h", StringValue(vpiHexStrVal, "deadbeef"), vpiNoDelay);
  EXPECT_EQ(WordsOf("top.h", 1), (Words{{0xDEADBEEFU, 0U}}));
}

TEST_F(PutsOfARun, ADecimalStringReachesPastTheFirstWord) {
  Run("module top; logic [71:0] d; endmodule\n");
  ErrorOfPut("top.d", StringValue(vpiDecStrVal, "18446744073709551621"),
             vpiNoDelay);
  EXPECT_EQ(WordsOf("top.d", 3), (Words{{5U, 0U}, {0U, 0U}, {1U, 0U}}));
}

TEST_F(PutsOfARun, ATimeSetsTheHighAndLowWords) {
  Run("module top; logic [63:0] t; endmodule\n");
  s_vpi_time time = {};
  time.type = vpiSimTime;
  time.high = 3;
  time.low = 7;
  s_vpi_value value = {};
  value.format = vpiTimeVal;
  value.value.time = &time;
  ErrorOfPut("top.t", value, vpiNoDelay);
  EXPECT_EQ(WordsOf("top.t", 2), (Words{{7U, 0U}, {3U, 0U}}));
}

TEST_F(PutsOfARun, ARealSetsAnIntegralVariableToTheSameValue) {
  Run("module top; int i; endmodule\n");
  s_vpi_value value = {};
  value.format = vpiRealVal;
  value.value.real = 7.0;
  EXPECT_EQ(ErrorOfPut("top.i", value, vpiNoDelay), 0);
  EXPECT_EQ(IntOf("top.i"), 7);
}

TEST_F(PutsOfARun, ANegativeIntegerSetsEveryWordOfAWideSignedVariable) {
  Run("module top; logic signed [95:0] w; endmodule\n");
  s_vpi_value value = {};
  value.format = vpiIntVal;
  value.value.integer = -1;
  ErrorOfPut("top.w", value, vpiNoDelay);
  EXPECT_EQ(WordsOf("top.w", 3),
            (Words{{0xFFFFFFFFU, 0U}, {0xFFFFFFFFU, 0U}, {0xFFFFFFFFU, 0U}}));
}

TEST_F(PutsOfARun, ANullHandleOrValueSetsNothingAndReturnsNull) {
  Run("module top; logic [7:0] v = 3; endmodule\n");
  s_vpi_value value = {};
  value.format = vpiIntVal;
  value.value.integer = 9;
  EXPECT_EQ(vpi_put_value(nullptr, &value, nullptr, vpiNoDelay), nullptr);
  EXPECT_EQ(vpi_put_value(NamedHandle("top.v"), nullptr, nullptr, vpiNoDelay),
            nullptr);
  EXPECT_EQ(IntOf("top.v"), 3);
}

TEST_F(PutsOfARun, AVectorSetsEveryWordItsArrayHolds) {
  Run("module top; logic [95:0] w; endmodule\n");
  s_vpi_vecval vec[3] = {{1, 0}, {2, 0}, {3, 4}};
  s_vpi_value value = {};
  value.format = vpiVectorVal;
  value.value.vector = vec;
  ErrorOfPut("top.w", value, vpiNoDelay);
  EXPECT_EQ(WordsOf("top.w", 3), (Words{{1U, 0U}, {2U, 0U}, {3U, 4U}}));
}

}  // namespace
}  // namespace delta
