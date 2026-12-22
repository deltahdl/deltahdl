#include <gtest/gtest.h>

#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#include "common/types.h"
#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/scheduler.h"
#include "simulator/sdf_parser.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

std::string DelayFile(const std::string& body) {
  return "(DELAYFILE (CELL (CELLTYPE \"top\") (INSTANCE top) (DELAY "
         "(ABSOLUTE " +
         body + "))))";
}

TEST(InterconnectDelaySim, AConstantConnectionsPendingDriveStillArrives) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module leaf(input logic [7:0] din, output logic [7:0] dout);\n"
      "  assign dout = din;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] out;\n"
      "  leaf u(.din(8'hA5), .dout(out));\n"
      "  initial begin\n"
      "    #7 $display(\"%b%b\", u.din === 8'hA5, out === 8'hA5);\n"
      "    #10 $display(\"%b%b\", u.din === 8'hA5, out === 8'hA5);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  SdfFile file;
  ASSERT_TRUE(ParseSdf(DelayFile("(PORT u/din (10))"), file));
  AnnotateSdfToManager(file, f.ctx.AcquireSpecifyManager(), SdfMtm::kTypical);
  std::ostringstream captured;
  std::streambuf* old_buf = std::cout.rdbuf(captured.rdbuf());
  f.scheduler.Run();
  std::cout.rdbuf(old_buf);

  EXPECT_EQ(captured.str(), "00\n11\n");
}

const char* const kPresetDriver =
    "module drv(output wire q);\n"
    "  reg r = 1'b1;\n"
    "  assign #3 q = r;\n"
    "endmodule\n";

const char* const kBareChild =
    "module child(inout wire p);\n"
    "endmodule\n";

const char* const kDrivingChild =
    "module child(inout wire p);\n"
    "  drv k(.q(p));\n"
    "endmodule\n";

std::string WholeNetDesign(const std::string& modules,
                           const std::string& top_items,
                           const std::string& body) {
  return modules + "module top;\n" + top_items +
         "  logic ok = 1'b0;\n"
         "  initial begin\n" +
         body +
         "  end\n"
         "endmodule\n";
}

Variable* RunAnnotatedFromTheStart(const std::string& src,
                                   const std::string& entry, SimFixture& f) {
  auto* design = ElaborateSrc(src, f);
  if (design == nullptr) return nullptr;
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  SdfFile file;
  EXPECT_TRUE(ParseSdf(DelayFile(entry), file));
  AnnotateSdfToManager(file, f.ctx.AcquireSpecifyManager(), SdfMtm::kTypical);
  f.scheduler.Run();
  return f.ctx.FindVariable("ok");
}

void ExpectPresetCase(const std::string& entry, const std::string& child,
                      const std::string& top_items, const std::string& checks) {
  SimFixture f;
  auto* ok = RunAnnotatedFromTheStart(
      WholeNetDesign(std::string(kPresetDriver) + child, top_items, checks),
      entry, f);
  ASSERT_NE(ok, nullptr);
  EXPECT_EQ(ok->value.ToUint64(), 1u);
}

TEST(InterconnectDelaySim,
     DISABLED_ADelayedAssignmentsPresetXReachesTheLoadAfterTheDelay) {
  ExpectPresetCase("(INTERCONNECT u1/q u2/d (10))",
                   "module sink(input wire d);\nendmodule\n",
                   "  wire n;\n  drv u1(.q(n));\n  sink u2(.d(n));\n",
                   "    #11 ok = (u2.d === 1'bx);\n"
                   "    #3 ok = ok && (u2.d === 1'b1);\n");
}

TEST(InterconnectDelaySim,
     DISABLED_APresetXOutsideAnInoutPortReachesItAcrossTheDelay) {
  ExpectPresetCase("(INTERCONNECT u1/q c/p (10))", kBareChild,
                   "  wire n;\n  drv u1(.q(n));\n  child c(.p(n));\n",
                   "    #11 ok = (c.p === 1'bx);\n"
                   "    #3 ok = ok && (c.p === 1'b1);\n");
}

TEST(InterconnectDelaySim, APresetXInsideAnInoutPortReachesTheNetOutside) {
  ExpectPresetCase("(PORT c/p (10))", kDrivingChild,
                   "  wire n;\n  child c(.p(n));\n",
                   "    #2 ok = (n === 1'bx);\n"
                   "    #2 ok = ok && (n === 1'b1);\n");
}

const char* const kCells =
    "module drv(output wire q);\n"
    "  reg r = 1'b0;\n"
    "  assign q = r;\n"
    "endmodule\n"
    "module quiet(output wire q);\n"
    "  assign q = 1'bz;\n"
    "endmodule\n"
    "module leaf(input wire d);\n"
    "endmodule\n"
    "module sink(input wire d);\n"
    "  leaf m1(.d(d));\n"
    "endmodule\n"
    "module child(inout wire p);\n"
    "  reg e = 1'bz;\n"
    "  assign p = e;\n"
    "endmodule\n";

struct Sample {
  uint64_t tick;
  const char* holds;
};

std::string SampledDesign(const std::string& items,
                          const std::vector<Sample>& samples) {
  std::ostringstream src;
  src << kCells << "module top;\n  wire n;\n  int held = 0;\n" << items;
  for (const Sample& sample : samples) {
    src << "  initial #" << sample.tick << " if (" << sample.holds
        << ") held = held + 1;\n";
  }
  src << "endmodule\n";
  return src.str();
}

void ExpectHeldAtEachIn(SimFixture& f, const std::string& entries,
                        const std::string& items,
                        const std::vector<Sample>& samples) {
  auto* design = ElaborateSrc(SampledDesign(items, samples), f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  SdfFile file;
  ASSERT_TRUE(ParseSdf(DelayFile(entries), file));
  SdfAnnotationResult result;
  Event* annotate = f.scheduler.GetEventPool().Acquire();
  annotate->callback = [&file, &f, &result]() {
    result = AnnotateSdfToManager(file, f.ctx.AcquireSpecifyManager(),
                                  SdfMtm::kTypical);
  };
  f.scheduler.ScheduleEvent(SimTime{1}, Region::kActive, annotate);
  f.scheduler.Run();
  EXPECT_TRUE(result.warnings.empty());
  auto* held = f.ctx.FindVariable("held");
  ASSERT_NE(held, nullptr);
  EXPECT_EQ(held->value.ToUint64(), samples.size());
}

void ExpectHeldAtEach(const std::string& entries, const std::string& items,
                      const std::vector<Sample>& samples) {
  SimFixture f;
  ExpectHeldAtEachIn(f, entries, items, samples);
}

void ExpectPulseAtLoad(const std::string& delays,
                       const std::vector<Sample>& samples) {
  ExpectHeldAtEach("(INTERCONNECT u1/q u2/d " + delays + ")",
                   "  drv u1(.q(n));\n"
                   "  sink u2(.d(n));\n"
                   "  initial #20 u1.r = 1'b1;\n"
                   "  initial #23 u1.r = 1'b0;\n",
                   samples);
}

TEST(InterconnectDelaySim, APulseShorterThanItsDelayNeverReachesTheLoad) {
  ExpectPulseAtLoad("(10)", {{.tick = 29, .holds = "u2.d === 1'b0"},
                             {.tick = 30, .holds = "u2.d === 1'b0"},
                             {.tick = 32, .holds = "u2.d === 1'b0"},
                             {.tick = 34, .holds = "u2.d === 1'b0"}});
}

TEST(InterconnectDelaySim, APulseBetweenItsLimitsIsAnXForItsWidth) {
  ExpectPulseAtLoad("((10) (2) (8))", {{.tick = 29, .holds = "u2.d === 1'b0"},
                                       {.tick = 31, .holds = "u2.d === 1'bx"},
                                       {.tick = 34, .holds = "u2.d === 1'b0"}});
}

TEST(InterconnectDelaySim, APulseAtItsErrorLimitReachesTheLoadWhole) {
  ExpectPulseAtLoad("((10) (0) (3))", {{.tick = 29, .holds = "u2.d === 1'b0"},
                                       {.tick = 31, .holds = "u2.d === 1'b1"},
                                       {.tick = 34, .holds = "u2.d === 1'b0"}});
}

TEST(InterconnectDelaySim, ATrailingEdgeDueFirstCancelsTheLeadingEdge) {
  ExpectPulseAtLoad("(10) (2)", {{.tick = 24, .holds = "u2.d === 1'b0"},
                                 {.tick = 26, .holds = "u2.d === 1'b0"},
                                 {.tick = 31, .holds = "u2.d === 1'b0"}});
}

TEST(InterconnectDelaySim, AnEdgeDueWithTheOneBeforeItLeavesItsOwnValue) {
  ExpectPulseAtLoad("(3) (0)", {{.tick = 22, .holds = "u2.d === 1'b0"},
                                {.tick = 24, .holds = "u2.d === 1'b0"},
                                {.tick = 40, .holds = "u2.d === 1'b0"}});
}

const char* const kOneDriverRises =
    "  drv u1(.q(n));\n"
    "  sink u2(.d(n));\n"
    "  initial #20 u1.r = 1'b1;\n";

TEST(InterconnectDelaySim, OverlappingDelaysEachEndAtTheirOwnLoad) {
  ExpectHeldAtEach(
      "(INTERCONNECT u1/q u2/d (3)) (INTERCONNECT u1/q u2/m1/d (7))",
      kOneDriverRises,
      {{.tick = 22, .holds = "u2.d === 1'b0 && u2.m1.d === 1'b0"},
       {.tick = 24, .holds = "u2.d === 1'b1 && u2.m1.d === 1'b0"},
       {.tick = 26, .holds = "u2.d === 1'b1 && u2.m1.d === 1'b0"},
       {.tick = 28, .holds = "u2.d === 1'b1 && u2.m1.d === 1'b1"}});
}

TEST(InterconnectDelaySim, ADelayToALoadBelowLeavesThePortAboveUndelayed) {
  ExpectHeldAtEach(
      "(INTERCONNECT u1/q u2/m1/d (7))", kOneDriverRises,
      {{.tick = 21, .holds = "u2.d === 1'b1 && u2.m1.d === 1'b0"},
       {.tick = 26, .holds = "u2.d === 1'b1 && u2.m1.d === 1'b0"},
       {.tick = 28, .holds = "u2.d === 1'b1 && u2.m1.d === 1'b1"}});
}

TEST(InterconnectDelaySim, ADelayToALoadReachesThePortBelowItAtTheSameTime) {
  ExpectHeldAtEach(
      "(INTERCONNECT u1/q u2/d (3))", kOneDriverRises,
      {{.tick = 22, .holds = "u2.d === 1'b0 && u2.m1.d === 1'b0"},
       {.tick = 24, .holds = "u2.d === 1'b1 && u2.m1.d === 1'b1"}});
}

TEST(InterconnectDelaySim, TwoSourcesReachANestedLoadEachAfterItsOwnDelay) {
  ExpectHeldAtEach(
      "(INTERCONNECT s1/q u2/m1/d (7)) (INTERCONNECT s2/q u2/d (9))"
      " (INTERCONNECT s1/q u2/d (4))",
      "  drv s1(.q(n));\n"
      "  drv s2(.q(n));\n"
      "  sink u2(.d(n));\n"
      "  initial #20 s1.r = 1'b1;\n"
      "  initial #40 s2.r = 1'b1;\n",
      {{.tick = 23, .holds = "u2.d === 1'b0 && u2.m1.d === 1'b0"},
       {.tick = 25, .holds = "u2.d === 1'bx && u2.m1.d === 1'bx"},
       {.tick = 48, .holds = "u2.d === 1'bx && u2.m1.d === 1'bx"},
       {.tick = 50, .holds = "u2.d === 1'b1 && u2.m1.d === 1'b1"}});
}

TEST(InterconnectDelaySim, ADriveAboveTheSourcePortTakesItsDelay) {
  ExpectHeldAtEach("(INTERCONNECT u1/q u2/d (5))",
                   "  quiet u1(.q(n));\n"
                   "  reg d = 1'b0;\n"
                   "  assign n = d;\n"
                   "  sink u2(.d(n));\n"
                   "  initial #20 d = 1'b1;\n",
                   {{.tick = 24, .holds = "n === 1'b1 && u2.d === 1'b0"},
                    {.tick = 26, .holds = "n === 1'b1 && u2.d === 1'b1"}});
}

TEST(InterconnectDelaySim, AnInoutLoadIsDelayedInwardAndNotOutward) {
  ExpectHeldAtEach("(INTERCONNECT u1/q c/p (5))",
                   "  child c(.p(n));\n"
                   "  drv u1(.q(n));\n"
                   "  initial if (0) $sdf_annotate(\"unused.sdf\");\n"
                   "  initial #20 u1.r = 1'b1;\n"
                   "  initial #40 c.e = 1'b0;\n",
                   {{.tick = 24, .holds = "n === 1'b1 && c.p === 1'b0"},
                    {.tick = 26, .holds = "n === 1'b1 && c.p === 1'b1"},
                    {.tick = 41, .holds = "n === 1'bx && c.p === 1'bx"}});
}

TEST(InterconnectDelaySim, ARunFinishedDuringTheDelayLeavesTheLoadUnchanged) {
  SimFixture f;
  ExpectHeldAtEachIn(f, "(PORT u2/d (10))",
                     std::string(kOneDriverRises) + "  initial #25 $finish;\n",
                     {{.tick = 24, .holds = "u1.q === 1'b1 && u2.d === 1'b0"}});
  auto* load = f.ctx.FindVariable("u2.d");
  ASSERT_NE(load, nullptr);
  EXPECT_TRUE(load->value.IsKnown());
  EXPECT_EQ(load->value.ToUint64(), 0u);
}

}  // namespace
