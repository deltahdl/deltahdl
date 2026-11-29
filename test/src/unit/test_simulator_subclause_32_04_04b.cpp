#include <gtest/gtest.h>

#include <iostream>
#include <sstream>
#include <string>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/sdf_parser.h"
#include "simulator/specify_sdf.h"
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
  AnnotateSdfToManager(file, f.ctx.AcquireSpecifyManager(), SdfMtm::kTypical,
                       {}, "top");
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
  AnnotateSdfToManager(file, f.ctx.AcquireSpecifyManager(), SdfMtm::kTypical,
                       {}, "top");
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

}  // namespace
