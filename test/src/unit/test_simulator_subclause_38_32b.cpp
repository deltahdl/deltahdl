#include <gtest/gtest.h>

#include <cstddef>
#include <vector>

#include "fixture_vpi_run.h"
#include "helpers_sdf_primitive_drivers.h"
#include "helpers_vpi_delays_fixture.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class PutDelaysOfAnObject : public DelayObjectsOfARun {
 protected:
  static PLI_INT32 PutCounting(vpiHandle obj, int count, int mtm, int pulsere) {
    std::vector<double> reals(ElementsFor(count, mtm, pulsere) + 1);
    for (std::size_t i = 0; i < reals.size(); ++i) {
      reals[i] = static_cast<double>(i + 1);
    }
    return PutReals(obj, reals, count, mtm, pulsere);
  }

  static void ExpectRefusedAndKept(vpiHandle obj, int count, int held) {
    const std::vector<double> kBefore = Reals(obj, held);
    EXPECT_EQ(PutCounting(obj, count, 0, 0), vpiError) << "count " << count;
    EXPECT_EQ(Reals(obj, held), kBefore) << "count " << count;
  }

  static void ExpectAccepted(vpiHandle obj, int count) {
    EXPECT_EQ(PutCounting(obj, count, 0, 0), 0) << "count " << count;
    const std::vector<double> kRead = Reals(obj, count);
    ASSERT_EQ(kRead.size(), static_cast<std::size_t>(count));
    EXPECT_DOUBLE_EQ(kRead.back(), count) << "count " << count;
  }
};

TEST_F(PutDelaysOfAnObject, PulsereOnlyTheSecondDelayBeginsAtTheFourthEntry) {
  vpiHandle path = PathAt(kPathToY);
  ASSERT_EQ(PutCounting(path, 2, 0, 1), 0);
  EXPECT_EQ(Reals(path, 2, 0, 1), (std::vector<double>{1, 2, 3, 4, 5, 6}));
}

TEST_F(PutDelaysOfAnObject, BothFlagsTheSecondDelayBeginsAtTheTenthEntry) {
  vpiHandle path = PathAt(kPathToY);
  ASSERT_EQ(PutCounting(path, 2, 1, 1), 0);
  const std::vector<double> kRead = Reals(path, 2, 1, 1);
  ASSERT_EQ(kRead.size(), 18u);
  EXPECT_DOUBLE_EQ(kRead[9], 10.0);
  EXPECT_DOUBLE_EQ(kRead[11], 12.0);
  EXPECT_DOUBLE_EQ(kRead[13], 14.0);
  EXPECT_DOUBLE_EQ(kRead[17], 18.0);
}

TEST_F(PutDelaysOfAnObject, APrimitiveRefusesNoneOrOneDelay) {
  ExpectRefusedAndKept(Gate(), 0, 2);
  ExpectRefusedAndKept(Gate(), 1, 2);
}

TEST_F(PutDelaysOfAnObject, AModulePathAcceptsThreeSixOrTwelveDelays) {
  ExpectAccepted(PathAt(kPathToY), 3);
  ExpectAccepted(PathAt(kPathToY), 6);
  ExpectAccepted(PathAt(kPathToY), 12);
}

TEST_F(PutDelaysOfAnObject, AModulePathRefusesEveryOtherCount) {
  for (const int kCount : {0, 4, 5, 7, 8, 9, 10, 11, 13}) {
    ExpectRefusedAndKept(PathAt(kPathToY), kCount, 1);
  }
}

TEST_F(PutDelaysOfAnObject, AnIntermodulePathAcceptsThreeDelays) {
  vpiHandle inter = InterModPath();
  ASSERT_NE(inter, nullptr);
  ExpectAccepted(inter, 3);
}

TEST_F(PutDelaysOfAnObject, AnIntermodulePathRefusesOneOrFourDelays) {
  vpiHandle inter = InterModPath();
  ASSERT_NE(inter, nullptr);
  ASSERT_EQ(PutReals(inter, {500, 500}, 2), 0);
  ExpectRefusedAndKept(inter, 1, 2);
  ExpectRefusedAndKept(inter, 4, 2);
}

TEST_F(PutDelaysOfAnObject, ASimTimeEntryTakesItsHighWord) {
  s_vpi_time da[2] = {};
  da[0].high = 1;
  da[0].low = 5;
  da[1].low = 7;
  s_vpi_delay delay = {};
  delay.da = da;
  delay.no_of_delays = 2;
  delay.time_type = vpiSimTime;
  vpi_put_delays(Gate(), &delay);

  s_vpi_time out[2] = {};
  s_vpi_delay get = {};
  get.da = out;
  get.no_of_delays = 2;
  get.time_type = vpiSimTime;
  vpi_get_delays(Gate(), &get);
  EXPECT_EQ(out[0].high, 1u);
  EXPECT_EQ(out[0].low, 5u);
  EXPECT_EQ(out[1].high, 0u);
  EXPECT_EQ(out[1].low, 7u);
}

TEST_F(PutDelaysOfAnObject, AMinTypMaxDelayOnlyPutKeepsEveryLimit) {
  vpiHandle path = PathAt(kPathToY);
  ASSERT_EQ(PutReals(path, {21, 22, 23}, 1, 1, 0), 0);
  EXPECT_EQ(Reals(path, 1, 1, 1),
            (std::vector<double>{21, 22, 23, 4, 4, 4, 8, 8, 8}));
}

TEST_F(PutDelaysOfAnObject, AnIntermodulePathKeepsLimitsAnEarlierPutSet) {
  vpiHandle inter = InterModPath();
  ASSERT_NE(inter, nullptr);
  ASSERT_EQ(PutCounting(inter, 2, 0, 1), 0);
  ASSERT_EQ(PutReals(inter, {40, 50}, 2), 0);
  EXPECT_EQ(Reals(inter, 2, 0, 1), (std::vector<double>{40, 2, 3, 50, 5, 6}));
}

using PutDelaysOfOneInstance = VpiDesignRun;

TEST_F(PutDelaysOfOneInstance, OnlyThatInstancesGateTakesThem) {
  Run("module c(input a, output y);\n"
      "  timeunit 1ns; timeprecision 1ns;\n"
      "  buf #(3, 4) g(y, a);\n"
      "endmodule\n"
      "module top(input a, output y, output z);\n"
      "  timeunit 1ns; timeprecision 1ns;\n"
      "  c u(a, y);\n"
      "  c v(a, z);\n"
      "  initial $noop;\n"
      "endmodule\n");
  vpiHandle gate = By("top.v.g");
  ASSERT_NE(gate, nullptr);

  s_vpi_time da[2] = {};
  for (s_vpi_time& entry : da) entry.type = vpiScaledRealTime;
  da[0].real = 5;
  da[1].real = 6;
  s_vpi_delay delay = {};
  delay.da = da;
  delay.no_of_delays = 2;
  delay.time_type = vpiScaledRealTime;
  vpi_put_delays(gate, &delay);

  const SpecifyManager* mgr = f_.ctx.GetSpecifyManager();
  ASSERT_NE(mgr, nullptr);
  const PrimitiveDriver* of_v = DriverFound(*mgr, "v.", "y");
  ASSERT_NE(of_v, nullptr);
  EXPECT_EQ(of_v->delays[0], 5u);
  EXPECT_EQ(of_v->delays[1], 6u);
  EXPECT_EQ(DriverFound(*mgr, "u.", "y"), nullptr);
}

}  // namespace
}  // namespace delta
