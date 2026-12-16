#include <gtest/gtest.h>

#include <ostream>
#include <string>
#include <vector>

#include "helpers_vpi_put_run.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

struct BitStrengths {
  PLI_INT32 logic = -1;
  PLI_INT32 s0 = 0;
  PLI_INT32 s1 = 0;
  bool operator==(const BitStrengths&) const = default;
};

std::ostream& operator<<(std::ostream& out, const BitStrengths& bit) {
  return out << "{logic " << bit.logic << ", s0 " << bit.s0 << ", s1 " << bit.s1
             << "}";
}

std::vector<BitStrengths> StrengthsIn(const s_vpi_value& value, int width) {
  std::vector<BitStrengths> bits;
  if (value.format != vpiStrengthVal || value.value.strength == nullptr) {
    return bits;
  }
  for (int i = 0; i < width; ++i) {
    const s_vpi_strengthval& bit = value.value.strength[i];
    bits.push_back({bit.logic, bit.s0, bit.s1});
  }
  return bits;
}

std::vector<BitStrengths> StrengthsOf(vpiHandle obj, int width = 1) {
  s_vpi_value value = {};
  value.format = vpiStrengthVal;
  vpi_get_value(obj, &value);
  return StrengthsIn(value, width);
}

using Bits = std::vector<BitStrengths>;

std::vector<BitStrengths>& Delivered() {
  static std::vector<BitStrengths> bits;
  return bits;
}

PLI_INT32 RecordStrength(p_cb_data data) {
  for (const BitStrengths& bit : StrengthsIn(*data->value, 1)) {
    Delivered().push_back(bit);
  }
  return 0;
}

class NetStrengthsOfARun : public VpiPutRun {
 protected:
  static Bits At(const char* name, int width = 1) {
    return StrengthsOf(By(name), width);
  }

  static void PutScalarAt(const char* name, PLI_INT32 scalar,
                          PLI_INT32 flags = vpiNoDelay) {
    s_vpi_value value = {};
    value.format = vpiScalarVal;
    value.value.scalar = scalar;
    vpi_put_value(vpi_handle_by_name(VpiText(name), nullptr), &value, nullptr,
                  flags);
  }
};

TEST_F(NetStrengthsOfARun, AKnownNetHoldsItsLevelOnItsValuesSide) {
  Run("module top;\n"
      "  wire su1, st1, pu1, we1, su0, st0, pu0, we0;\n"
      "  assign (supply1, supply0) su1 = 1'b1;\n"
      "  assign (strong1, strong0) st1 = 1'b1;\n"
      "  assign (pull1, pull0) pu1 = 1'b1;\n"
      "  assign (weak1, weak0) we1 = 1'b1;\n"
      "  assign (supply1, supply0) su0 = 1'b0;\n"
      "  assign (strong1, strong0) st0 = 1'b0;\n"
      "  assign (pull1, pull0) pu0 = 1'b0;\n"
      "  assign (weak1, weak0) we0 = 1'b0;\n"
      "endmodule\n");
  EXPECT_EQ(At("top.su1"), (Bits{{vpi1, vpiHiZ, vpiSupplyDrive}}));
  EXPECT_EQ(At("top.st1"), (Bits{{vpi1, vpiHiZ, vpiStrongDrive}}));
  EXPECT_EQ(At("top.pu1"), (Bits{{vpi1, vpiHiZ, vpiPullDrive}}));
  EXPECT_EQ(At("top.we1"), (Bits{{vpi1, vpiHiZ, vpiWeakDrive}}));
  EXPECT_EQ(At("top.su0"), (Bits{{vpi0, vpiSupplyDrive, vpiHiZ}}));
  EXPECT_EQ(At("top.st0"), (Bits{{vpi0, vpiStrongDrive, vpiHiZ}}));
  EXPECT_EQ(At("top.pu0"), (Bits{{vpi0, vpiPullDrive, vpiHiZ}}));
  EXPECT_EQ(At("top.we0"), (Bits{{vpi0, vpiWeakDrive, vpiHiZ}}));
}

TEST_F(NetStrengthsOfARun, ATriregHoldsItsChargeAtItsOwnLevel) {
  Run("module top;\n"
      "  logic en = 1'b1;\n"
      "  trireg (large) la; trireg (medium) me; trireg (small) sm;\n"
      "  assign la = en ? 1'b1 : 1'bz;\n"
      "  assign me = en ? 1'b0 : 1'bz;\n"
      "  assign sm = en ? 1'b1 : 1'bz;\n"
      "  initial #1 en = 1'b0;\n"
      "endmodule\n");
  EXPECT_EQ(At("top.la"), (Bits{{vpi1, vpiHiZ, vpiLargeCharge}}));
  EXPECT_EQ(At("top.me"), (Bits{{vpi0, vpiMediumCharge, vpiHiZ}}));
  EXPECT_EQ(At("top.sm"), (Bits{{vpi1, vpiHiZ, vpiSmallCharge}}));
}

TEST_F(NetStrengthsOfARun, ANetAtZHoldsHighImpedanceOnBothSides) {
  Run("module top; wire undriven; wire driven; assign driven = 1'bz;\n"
      "endmodule\n");
  EXPECT_EQ(At("top.undriven"), (Bits{{vpiZ, vpiHiZ, vpiHiZ}}));
  EXPECT_EQ(At("top.driven"), (Bits{{vpiZ, vpiHiZ, vpiHiZ}}));
}

TEST_F(NetStrengthsOfARun, AnUndrivenNetOfASourcedTypeHoldsThatSourcesLevel) {
  Run("module top; supply0 s0; supply1 s1; tri0 t0; tri1 t1; endmodule\n");
  EXPECT_EQ(At("top.s0"), (Bits{{vpi0, vpiSupplyDrive, vpiHiZ}}));
  EXPECT_EQ(At("top.s1"), (Bits{{vpi1, vpiHiZ, vpiSupplyDrive}}));
  EXPECT_EQ(At("top.t0"), (Bits{{vpi0, vpiPullDrive, vpiHiZ}}));
  EXPECT_EQ(At("top.t1"), (Bits{{vpi1, vpiHiZ, vpiPullDrive}}));
}

TEST_F(NetStrengthsOfARun, AnUnknownNetHoldsTheHighestLevelOfEachSide) {
  Run("module top;\n"
      "  wire even, uneven;\n"
      "  logic c = 1'bx;\n"
      "  assign (weak1, weak0) even = 1'b1;\n"
      "  assign (weak1, weak0) even = 1'b0;\n"
      "  bufif1 (pull1, pull0) b1(uneven, 1'b1, c);\n"
      "  bufif0 (weak1, weak0) b0(uneven, 1'b0, c);\n"
      "endmodule\n");
  EXPECT_EQ(At("top.even"), (Bits{{vpiX, vpiWeakDrive, vpiWeakDrive}}));
  EXPECT_EQ(At("top.uneven"), (Bits{{vpiX, vpiWeakDrive, vpiPullDrive}}));
}

TEST_F(NetStrengthsOfARun, AnUnsureThreeStateOutputHoldsLevelsOnOneSide) {
  Run("module top;\n"
      "  wire h, l; logic c = 1'bx;\n"
      "  bufif1 bh(h, 1'b1, c); bufif1 bl(l, 1'b0, c);\n"
      "endmodule\n");
  const Bits kHigh = At("top.h");
  ASSERT_EQ(kHigh.size(), 1u);
  EXPECT_EQ(kHigh[0].s0, vpiHiZ);
  EXPECT_EQ(kHigh[0].s1, vpiStrongDrive);
  const Bits kLow = At("top.l");
  ASSERT_EQ(kLow.size(), 1u);
  EXPECT_EQ(kLow[0].s0, vpiStrongDrive);
  EXPECT_EQ(kLow[0].s1, vpiHiZ);
}

constexpr const char* kMixedVector =
    "module top;\n"
    "  wire [3:0] v; logic [1:0] i = 2'd2; wire picked, fixed;\n"
    "  assign v[0] = 1'b1;\n"
    "  pullup pu(v[1]);\n"
    "  pulldown (weak0) pd(v[2]);\n"
    "  assign picked = v[i];\n"
    "  assign fixed = v[1];\n"
    "endmodule\n";

TEST_F(NetStrengthsOfARun, EachBitOfAVectorCarriesItsOwnPairOfLevels) {
  Run(kMixedVector);
  EXPECT_EQ(At("top.v", 4), (Bits{{vpi1, vpiHiZ, vpiStrongDrive},
                                  {vpi1, vpiHiZ, vpiPullDrive},
                                  {vpi0, vpiWeakDrive, vpiHiZ},
                                  {vpiZ, vpiHiZ, vpiHiZ}}));
}

TEST_F(NetStrengthsOfARun, ANetBitReportsTheLevelsOfThatBit) {
  Run(kMixedVector);
  EXPECT_EQ(At("top.v[0]"), (Bits{{vpi1, vpiHiZ, vpiStrongDrive}}));
  EXPECT_EQ(At("top.v[1]"), (Bits{{vpi1, vpiHiZ, vpiPullDrive}}));
  EXPECT_EQ(At("top.v[2]"), (Bits{{vpi0, vpiWeakDrive, vpiHiZ}}));
}

TEST_F(NetStrengthsOfARun, ASelectByAVariableReportsTheBitItPicks) {
  Run(kMixedVector);
  for (vpiHandle assign : ObjectsOf(vpiContAssign, By("top"))) {
    const std::string kLhs = vpi_get_str(vpiName, vpi_handle(vpiLhs, assign));
    vpiHandle rhs = vpi_handle(vpiRhs, assign);
    if (kLhs == "picked") {
      EXPECT_EQ(StrengthsOf(rhs), (Bits{{vpi0, vpiWeakDrive, vpiHiZ}}));
    } else if (kLhs == "fixed") {
      EXPECT_EQ(StrengthsOf(rhs), (Bits{{vpi1, vpiHiZ, vpiPullDrive}}));
    }
  }
}

TEST_F(NetStrengthsOfARun, AMemberOfAStructuredNetReportsItsOwnBits) {
  Run("module top;\n"
      "  tri1 struct packed {\n"
      "    logic hi; struct packed { logic a; logic [1:0] b; } lo;\n"
      "  } s;\n"
      "  assign s = 4'b1z0z;\n"
      "endmodule\n");
  EXPECT_EQ(At("top.s.hi"), (Bits{{vpi1, vpiHiZ, vpiStrongDrive}}));
  EXPECT_EQ(At("top.s.lo.a"), (Bits{{vpi1, vpiHiZ, vpiPullDrive}}));
  EXPECT_EQ(At("top.s.lo.b", 2), (Bits{{vpi1, vpiHiZ, vpiPullDrive},
                                       {vpi0, vpiStrongDrive, vpiHiZ}}));
}

TEST_F(NetStrengthsOfARun, AnElementOfANetArrayReportsItsOwnLevels) {
  Run("module top;\n"
      "  wire a [2];\n"
      "  assign a[0] = 1'b1;\n"
      "  pullup pu(a[1]);\n"
      "endmodule\n");
  EXPECT_EQ(At("top.a[0]"), (Bits{{vpi1, vpiHiZ, vpiStrongDrive}}));
  EXPECT_EQ(At("top.a[1]"), (Bits{{vpi1, vpiHiZ, vpiPullDrive}}));
}

TEST_F(NetStrengthsOfARun, APrimitivesTerminalReportsTheNetsLevel) {
  Run("module top; wire p; pullup pu(p); endmodule\n");
  vpiHandle pull = Named(vpiPrimitive, By("top"), "pu");
  ASSERT_NE(pull, nullptr);
  const std::vector<vpiHandle> kTerms = ObjectsOf(vpiPrimTerm, pull);
  ASSERT_EQ(kTerms.size(), 1u);
  EXPECT_EQ(StrengthsOf(kTerms[0]), (Bits{{vpi1, vpiHiZ, vpiPullDrive}}));
}

TEST_F(NetStrengthsOfARun, AVariableIsReportedStrongWhateverDrivesIt) {
  Run("module top;\n"
      "  wire w; logic v; assign (weak1, weak0) w = 1'b1; assign v = w;\n"
      "endmodule\n");
  EXPECT_EQ(At("top.w"), (Bits{{vpi1, vpiHiZ, vpiWeakDrive}}));
  EXPECT_EQ(At("top.v"), (Bits{{vpi1, vpiStrongDrive, vpiStrongDrive}}));
}

TEST_F(NetStrengthsOfARun, AReleasedNetReportsTheLevelOfItsDriversAgain) {
  Run("module top;\n"
      "  wire held, undriven; pullup pu(held);\n"
      "  initial begin\n"
      "    force held = 1'b0; force undriven = 1'b1;\n"
      "    #1 release held; release undriven;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(At("top.held"), (Bits{{vpi1, vpiHiZ, vpiPullDrive}}));
  EXPECT_EQ(At("top.undriven"), (Bits{{vpiZ, vpiHiZ, vpiHiZ}}));
}

TEST_F(NetStrengthsOfARun, AForceOnOneBitLeavesTheLevelsOfTheOthers) {
  Run("module top;\n"
      "  wire [1:0] undriven, driven; pullup pu(driven[0]);\n"
      "  pullup pw(driven[1]);\n"
      "  initial begin force undriven[1] = 1'b0; force driven[1] = 1'b0; end\n"
      "endmodule\n");
  const Bits kUndriven = At("top.undriven", 2);
  ASSERT_EQ(kUndriven.size(), 2u);
  EXPECT_EQ(kUndriven[0], (BitStrengths{vpiZ, vpiHiZ, vpiHiZ}));
  EXPECT_EQ(kUndriven[1].logic, vpi0);
  EXPECT_NE(kUndriven[1].s0, vpiHiZ);
  EXPECT_EQ(kUndriven[1].s1, vpiHiZ);
  const Bits kDriven = At("top.driven", 2);
  ASSERT_EQ(kDriven.size(), 2u);
  EXPECT_EQ(kDriven[0], (BitStrengths{vpi1, vpiHiZ, vpiPullDrive}));
  EXPECT_EQ(kDriven[1].logic, vpi0);
  EXPECT_EQ(kDriven[1].s1, vpiHiZ);
}

TEST_F(NetStrengthsOfARun, APutValueMovesTheLevelsToItsOwnSide) {
  Putter() = [] {
    PutScalarAt("top.w", vpi1);
    PutScalarAt("top.v[1]", vpi1);
    PutScalarAt("top.f", vpi1, vpiForceFlag);
    PutScalarAt("top.s.lo", vpi1);
  };
  Run("module top;\n"
      "  wire w, f; wire [1:0] v;\n"
      "  tri0 struct packed { logic hi; logic lo; } s;\n"
      "  pulldown p0(w); pulldown p1(f); pulldown p2(v[0]);\n"
      "  pulldown p3(v[1]);\n"
      "  initial #1 $put;\n"
      "endmodule\n");
  for (const char* name : {"top.w", "top.f", "top.v[1]", "top.s.lo"}) {
    const Bits kPut = At(name);
    ASSERT_EQ(kPut.size(), 1u) << name;
    EXPECT_EQ(kPut[0].logic, vpi1) << name;
    EXPECT_EQ(kPut[0].s0, vpiHiZ) << name;
    EXPECT_NE(kPut[0].s1, vpiHiZ) << name;
  }
  EXPECT_EQ(At("top.v[0]"), (Bits{{vpi0, vpiPullDrive, vpiHiZ}}));
  EXPECT_EQ(At("top.s.hi"), (Bits{{vpi0, vpiPullDrive, vpiHiZ}}));
}

TEST_F(NetStrengthsOfARun, ADriverChangeAfterAPutRestoresTheDriversLevel) {
  Putter() = [] { PutScalarAt("top.w", vpi1); };
  Run("module top;\n"
      "  logic d = 1'b1; wire w; assign (pull1, pull0) w = d;\n"
      "  initial begin #1 $put; #1 d = 1'b0; end\n"
      "endmodule\n");
  EXPECT_EQ(At("top.w"), (Bits{{vpi0, vpiPullDrive, vpiHiZ}}));
}

TEST_F(NetStrengthsOfARun, AValueChangeCallbackIsGivenTheNewLevel) {
  Delivered().clear();
  Putter() = [] {
    static s_vpi_value asked = {};
    asked.format = vpiStrengthVal;
    static s_vpi_time when = {};
    when.type = vpiSuppressTime;
    s_cb_data data = {};
    data.reason = cbValueChange;
    data.cb_rtn = &RecordStrength;
    data.obj = vpi_handle_by_name(VpiText("top.w"), nullptr);
    data.time = &when;
    data.value = &asked;
    vpi_register_cb(&data);
  };
  Run("module top;\n"
      "  logic en = 1'b1; wire w;\n"
      "  assign w = en ? 1'b1 : 1'bz;\n"
      "  assign (weak1, weak0) w = 1'b1;\n"
      "  initial begin #1 $put; #1 en = 1'b0; end\n"
      "endmodule\n");
  EXPECT_EQ(Delivered(), (Bits{{vpi1, vpiHiZ, vpiWeakDrive}}));
}

}  // namespace
}  // namespace delta
