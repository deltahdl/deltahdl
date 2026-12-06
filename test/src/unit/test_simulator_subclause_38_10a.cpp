#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "helpers_vpi_delays_fixture.h"
#include "simulator/sim_context.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

using GetDelaysOfARun = DelayObjectsOfARun;

TEST_F(GetDelaysOfARun, RetrievesDelaysInSourceOrder) {
  EXPECT_EQ(Reals(Switch(), 3), (std::vector<double>{11, 22, 33}));
}

TEST_F(GetDelaysOfARun, TimeTypeControlsFormat) {
  s_vpi_time as_real[2] = {};
  s_vpi_delay real_delay = {};
  real_delay.da = as_real;
  real_delay.no_of_delays = 2;
  real_delay.time_type = vpiScaledRealTime;
  vpi_get_delays(Gate(), &real_delay);
  EXPECT_DOUBLE_EQ(as_real[0].real, 5.0);
  EXPECT_EQ(as_real[0].low, 0u);

  s_vpi_time as_sim[2] = {};
  s_vpi_delay sim_delay = {};
  sim_delay.da = as_sim;
  sim_delay.no_of_delays = 2;
  sim_delay.time_type = vpiSimTime;
  vpi_get_delays(Gate(), &sim_delay);
  EXPECT_EQ(as_sim[0].low, 5u);
  EXPECT_DOUBLE_EQ(as_sim[0].real, 0.0);
}

TEST_F(GetDelaysOfARun, IgnoresInputEntryTypeFlag) {
  s_vpi_time da[2] = {};
  da[0].type = 999;
  da[1].type = -42;
  s_vpi_delay delay = {};
  delay.da = da;
  delay.no_of_delays = 2;
  delay.time_type = vpiScaledRealTime;
  vpi_get_delays(Gate(), &delay);

  EXPECT_EQ(da[0].type, vpiScaledRealTime);
  EXPECT_EQ(da[1].type, vpiScaledRealTime);
  EXPECT_DOUBLE_EQ(da[0].real, 5.0);
  EXPECT_DOUBLE_EQ(da[1].real, 9.0);
}

TEST_F(GetDelaysOfARun, MtmAndPulsereExpandToNineElements) {
  EXPECT_EQ(Reals(PathAt(kPathToW), 1, 1, 1),
            (std::vector<double>{11, 12, 13, 4, 4, 4, 7, 7, 7}));
}

TEST_F(GetDelaysOfARun, IllegalNoOfDelaysForPrimitiveIsRejected) {
  s_vpi_time da[4] = {};
  da[0].real = -1.0;
  s_vpi_delay delay = {};
  delay.da = da;
  delay.no_of_delays = 4;
  delay.time_type = vpiScaledRealTime;
  vpi_get_delays(Gate(), &delay);
  const PLI_INT32 kLevel = vpi_chk_error(nullptr);

  EXPECT_EQ(kLevel, vpiError);
  EXPECT_DOUBLE_EQ(da[0].real, -1.0);
}

TEST_F(GetDelaysOfARun, TimingCheckNoOfDelaysMatchesLimitCount) {
  ASSERT_NE(Check(), nullptr);
  EXPECT_EQ(ReadLevel(Check(), 2), 0);
  EXPECT_EQ(Reals(Check(), 2), (std::vector<double>{2, 4}));
  EXPECT_EQ(ReadLevel(Check(), 1), vpiError);
  EXPECT_EQ(ReadLevel(Check(), 3), vpiError);
}

TEST_F(GetDelaysOfARun, ModulePathLegalSetAcceptsSixRejectsFour) {
  vpiHandle path = PathAt(kPathToZ);
  ASSERT_NE(path, nullptr);
  EXPECT_EQ(ReadLevel(path, 6), 0);
  EXPECT_EQ(Reals(path, 6), (std::vector<double>{1, 2, 3, 4, 5, 6}));

  s_vpi_time bad[4] = {};
  bad[0].real = -1.0;
  s_vpi_delay bad_delay = {};
  bad_delay.da = bad;
  bad_delay.no_of_delays = 4;
  bad_delay.time_type = vpiScaledRealTime;
  vpi_get_delays(path, &bad_delay);
  const PLI_INT32 kLevel = vpi_chk_error(nullptr);

  EXPECT_EQ(kLevel, vpiError);
  EXPECT_DOUBLE_EQ(bad[0].real, -1.0);
}

TEST_F(GetDelaysOfARun, NullArgumentsAreSafe) {
  vpi_get_delays(Gate(), nullptr);

  s_vpi_delay no_array = {};
  no_array.no_of_delays = 2;
  no_array.time_type = vpiScaledRealTime;
  vpi_get_delays(Gate(), &no_array);

  s_vpi_time da[2] = {};
  s_vpi_delay delay = {};
  delay.da = da;
  delay.no_of_delays = 2;
  delay.time_type = vpiScaledRealTime;
  vpi_get_delays(nullptr, &delay);

  EXPECT_EQ(Reals(Gate(), 2), (std::vector<double>{5, 9}));
}

TEST_F(GetDelaysOfARun, EachCategoryAcceptsItsOwnDelayCounts) {
  EXPECT_EQ(ReadLevel(PathAt(kPathToY), 3), 0);
  EXPECT_EQ(ReadLevel(PathAt(kPathToY), 12), 0);
  vpiHandle inter = InterModPath();
  ASSERT_NE(inter, nullptr);
  EXPECT_EQ(ReadLevel(inter, 3), 0);
  EXPECT_EQ(ReadLevel(inter, 4), vpiError);
  vpiHandle port = ReceiverPort("i");
  ASSERT_NE(port, nullptr);
  EXPECT_EQ(ReadLevel(port, 2), 0);
  EXPECT_EQ(ReadLevel(port, 1), vpiError);
  vpiHandle bit = vpi_handle_by_index(ReceiverPort("v"), 0);
  ASSERT_NE(bit, nullptr);
  ASSERT_EQ(vpi_get(vpiType, bit), vpiPortBit);
  EXPECT_EQ(ReadLevel(bit, 3), 0);
  EXPECT_EQ(ReadLevel(bit, 4), vpiError);
  ASSERT_NE(DelayedAssign(), nullptr);
  EXPECT_EQ(ReadLevel(DelayedAssign(), 3), 0);
  EXPECT_EQ(ReadLevel(DelayedAssign(), 4), vpiError);
  EXPECT_EQ(ReadLevel(By("top.link"), 2), vpiError);
}

TEST_F(GetDelaysOfARun, APortThatIsNoInterfacePortIsJudgedByItsCategory) {
  s_vpi_time da[1] = {};
  s_vpi_delay delay = {};
  delay.da = da;
  delay.no_of_delays = 1;
  delay.time_type = vpiScaledRealTime;
  vpi_get_delays(ReceiverPort("i"), &delay);
  s_vpi_error_info info = {};
  const PLI_INT32 kLevel = vpi_chk_error(&info);
  EXPECT_EQ(kLevel, vpiError);
  EXPECT_STREQ(info.message,
               "vpi_get_delays(): the requested number of delays is not legal "
               "for this object");
}

int g_paths_seen = 0;
uint64_t g_smallest_delay = 0;
uint64_t g_largest_delay = 0;

PLI_INT32 DisplayPathDelaysCalltf(PLI_BYTE8*) {
  vpiHandle mod = vpi_handle_by_name(VpiText("m1"), nullptr);
  if (mod == nullptr) return 0;
  vpiHandle paths = vpi_iterate(vpiModPath, mod);
  if (paths == nullptr) return 0;

  for (vpiHandle path = vpi_scan(paths); path != nullptr;
       path = vpi_scan(paths)) {
    ++g_paths_seen;
    s_vpi_time da[1] = {};
    s_vpi_delay delays = {};
    delays.da = da;
    delays.no_of_delays = 1;
    delays.time_type = vpiSimTime;
    vpi_get_delays(path, &delays);

    uint64_t got = da[0].low;
    if (g_paths_seen == 1) {
      g_smallest_delay = got;
      g_largest_delay = got;
    } else if (got < g_smallest_delay) {
      g_smallest_delay = got;
    } else if (got > g_largest_delay) {
      g_largest_delay = got;
    }
  }
  return 0;
}

void RegisterPathDelayProbe() {
  g_paths_seen = 0;
  g_smallest_delay = 0;
  g_largest_delay = 0;

  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$probe");
  data.calltf = &DisplayPathDelaysCalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
}

void RunAModuleOfTwoPaths(SimFixture& f) {
  auto* design = ElaborateSrc(
      "module m(input a, input c, output b, output d);\n"
      "  assign b = a;\n"
      "  assign d = c;\n"
      "  specify\n"
      "    (a => b) = 3;\n"
      "    (c => d) = 9;\n"
      "  endspecify\n"
      "endmodule\n"
      "module t;\n"
      "  wire p, q, r, s;\n"
      "  m m1(p, q, r, s);\n"
      "  initial $probe;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
}

class VpiGetDelaysInARun : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext vpi_ctx_;
};

TEST_F(VpiGetDelaysInARun, TheDesignsModulePathsAreObjectsToRetrieveFrom) {
  RegisterPathDelayProbe();

  SimFixture f;
  RunAModuleOfTwoPaths(f);

  EXPECT_EQ(g_paths_seen, 2);
}

TEST_F(VpiGetDelaysInARun, TheRetrievedDelayIsTheOneTheSourceDeclared) {
  RegisterPathDelayProbe();

  SimFixture f;
  RunAModuleOfTwoPaths(f);

  ASSERT_EQ(g_paths_seen, 2);
  EXPECT_GT(g_smallest_delay, 0u);
  EXPECT_EQ(g_largest_delay, g_smallest_delay * 3);
}

TEST_F(ContAssignDelaysOfARun, AContinuousAssignmentsDelaysAreRead) {
  EXPECT_EQ(ContAssignDelaysRead(), (std::vector<uint32_t>{3, 4}));
}

std::vector<double> MtmMultiples(vpiHandle obj, int count = 2) {
  s_vpi_time da[6] = {};
  s_vpi_delay delay = {};
  delay.da = da;
  delay.no_of_delays = count;
  delay.time_type = vpiSimTime;
  delay.mtm_flag = 1;
  vpi_get_delays(obj, &delay);
  std::vector<double> multiples;
  if (da[0].low == 0) return multiples;
  for (int k = 0; k < 3 * count; ++k) {
    multiples.push_back(static_cast<double>(da[k].low) /
                        static_cast<double>(da[0].low));
  }
  return multiples;
}

using MtmDelaysOfARun = VpiDesignRun;

std::vector<double> OneToSix() { return {1, 2, 3, 4, 5, 6}; }

TEST_F(MtmDelaysOfARun, AGatesMinTypMaxDelaysAreRead) {
  Run("module top(input a, output y);\n"
      "  buf #(1:2:3, 4:5:6) g(y, a);\n"
      "  initial $noop;\n"
      "endmodule\n");
  vpiHandle g = By("top.g");
  ASSERT_NE(g, nullptr);
  EXPECT_EQ(MtmMultiples(g), OneToSix());
}

TEST_F(MtmDelaysOfARun, AContinuousAssignmentsMinTypMaxDelaysAreRead) {
  Run("module top(input a, output y);\n"
      "  assign #(1:2:3, 4:5:6) y = a;\n"
      "  initial $noop;\n"
      "endmodule\n");
  std::vector<vpiHandle> assigns = ObjectsOf(vpiContAssign, By("top"));
  ASSERT_EQ(assigns.size(), 1u);
  EXPECT_EQ(MtmMultiples(assigns[0]), OneToSix());
}

TEST_F(MtmDelaysOfARun, AModulePathsMinTypMaxDelaysAreRead) {
  Run("module top(input a, output y);\n"
      "  assign y = a;\n"
      "  specify\n"
      "    (a => y) = (1:2:3, 4:5:6);\n"
      "  endspecify\n"
      "  initial $noop;\n"
      "endmodule\n");
  std::vector<vpiHandle> paths = ObjectsOf(vpiModPath, By("top"));
  ASSERT_EQ(paths.size(), 1u);
  EXPECT_EQ(MtmMultiples(paths[0]), OneToSix());
}

TEST_F(MtmDelaysOfARun, ADelayControlsMinTypMaxDelayIsRead) {
  Run("module top; initial #(1:2:3) $noop; endmodule\n");
  vpiHandle procs = vpi_iterate(vpiProcess, By("top"));
  ASSERT_NE(procs, nullptr);
  vpiHandle control = vpi_handle(vpiStmt, vpi_scan(procs));
  ASSERT_NE(control, nullptr);
  ASSERT_EQ(vpi_get(vpiType, control), vpiDelayControl);
  EXPECT_EQ(MtmMultiples(control, 1), (std::vector<double>{1, 2, 3}));
}

TEST_F(MtmDelaysOfARun, AModulePathOfNoWrittenDelayReadsItsRunDelay) {
  Run("module top(input a, output y); assign y = a; initial $noop;\n"
      "endmodule\n");
  PathDelay path;
  path.src_port = "a";
  path.dst_port = "y";
  path.delay_count = 1;
  path.delays[0] = 7;
  f_.ctx.AcquireSpecifyManager().MutablePathDelays().push_back(path);
  VpiContext reattached;
  SetGlobalVpiContext(&reattached);
  reattached.Attach(f_.ctx);
  std::vector<vpiHandle> paths = ObjectsOf(vpiModPath, By("top"));
  ASSERT_EQ(paths.size(), 1u);
  EXPECT_EQ(MtmMultiples(paths[0], 1), (std::vector<double>{1, 1, 1}));
}

}  // namespace
}  // namespace delta
