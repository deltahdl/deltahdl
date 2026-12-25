#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

using Names = std::vector<std::string>;

constexpr const char* kPairBelowTheTop =
    "module drv(output wire o); assign o = 1'b1; endmodule\n"
    "module rcv(input wire i); endmodule\n"
    "module mid;\n"
    "  if (1) begin : g\n"
    "    wire w;\n"
    "    drv a(.o(w));\n"
    "    rcv b(.i(w));\n"
    "  end\n"
    "endmodule\n"
    "module top; mid m(); endmodule\n";

class GenBlockInstancesBelowTheTop : public VpiDesignRun {
 protected:
  void RunAllTops(const std::string& src) {
    auto* design = ElaborateSrcAllTops(src, f_);
    ASSERT_NE(design, nullptr);
    ASSERT_FALSE(f_.has_errors);
    LowerAndRun(design, f_);
  }

  static void ExpectSame(vpiHandle reached, const std::string& name) {
    ASSERT_NE(reached, nullptr) << name;
    EXPECT_EQ(VpiObjectOf(reached), VpiObjectOf(By(name))) << name;
  }
};

TEST_F(GenBlockInstancesBelowTheTop, AreReachedFromTheirGenScopeAlone) {
  Run(kPairBelowTheTop);
  EXPECT_EQ(NamesOf(vpiModule, By("top.m")), Names{});
  EXPECT_EQ(NamesOf(vpiModule, By("top.m.g")), (Names{"a", "b"}));
}

TEST_F(GenBlockInstancesBelowTheTop, PortsReachBothOfTheirConnections) {
  Run(kPairBelowTheTop);
  vpiHandle o = Named(vpiPort, By("top.m.g.a"), "o");
  vpiHandle i = Named(vpiPort, By("top.m.g.b"), "i");
  ASSERT_NE(o, nullptr);
  ASSERT_NE(i, nullptr);
  ExpectSame(vpi_handle(vpiLowConn, o), "top.m.g.a.o");
  ExpectSame(vpi_handle(vpiLowConn, i), "top.m.g.b.i");
  ExpectSame(vpi_handle(vpiHighConn, o), "top.m.g.w");
  ExpectSame(vpi_handle(vpiHighConn, i), "top.m.g.w");
}

TEST_F(GenBlockInstancesBelowTheTop, ConnectedPortsReachTheirIntermodulePath) {
  Run(kPairBelowTheTop);
  vpiHandle o = Named(vpiPort, By("top.m.g.a"), "o");
  vpiHandle i = Named(vpiPort, By("top.m.g.b"), "i");
  ASSERT_NE(o, nullptr);
  ASSERT_NE(i, nullptr);
  vpiHandle path = vpi_handle_multi(vpiInterModPath, o, i);
  ASSERT_NE(path, nullptr);
  EXPECT_EQ(vpi_get(vpiType, path), vpiInterModPath);
}

TEST_F(GenBlockInstancesBelowTheTop, ReachTheirModulePathsAndTimingChecks) {
  Run("module leaf(input wire c, input wire d, output wire q);\n"
      "  reg ntf;\n"
      "  assign q = d;\n"
      "  specify\n"
      "    (d => q) = 2;\n"
      "    $setup(d, posedge c, 3, ntf);\n"
      "  endspecify\n"
      "endmodule\n"
      "module mid;\n"
      "  if (1) begin : g\n"
      "    wire c, d, q;\n"
      "    leaf u(.c(c), .d(d), .q(q));\n"
      "  end\n"
      "endmodule\n"
      "module top; mid m(); endmodule\n");
  EXPECT_EQ(NamesOf(vpiModule, By("top.m")), Names{});
  const std::vector<vpiHandle> kPaths = ObjectsOf(vpiModPath, By("top.m.g.u"));
  ASSERT_EQ(kPaths.size(), 1u);
  const std::vector<vpiHandle> kInputs = ObjectsOf(vpiModPathIn, kPaths[0]);
  ASSERT_EQ(kInputs.size(), 1u);
  ExpectSame(vpi_handle(vpiExpr, kInputs[0]), "top.m.g.u.d");
  const std::vector<vpiHandle> kChecks = ObjectsOf(vpiTchk, By("top.m.g.u"));
  ASSERT_EQ(kChecks.size(), 1u);
  EXPECT_EQ(vpi_get(vpiTchkType, kChecks[0]), vpiSetup);
  ExpectSame(vpi_handle(vpiTchkNotifier, kChecks[0]), "top.m.g.u.ntf");
}

TEST_F(GenBlockInstancesBelowTheTop, HoldTheInstancesOfTheirOwnGenBlocks) {
  Run("module leaf(input wire i); endmodule\n"
      "module sub;\n"
      "  if (1) begin : h wire w; leaf v(.i(w)); end\n"
      "endmodule\n"
      "module mid; if (1) begin : g sub u(); end endmodule\n"
      "module top; mid m(); endmodule\n");
  EXPECT_EQ(NamesOf(vpiModule, By("top.m.g")), Names{"u"});
  EXPECT_EQ(NamesOf(vpiModule, By("top.m.g.u")), Names{});
  EXPECT_EQ(NamesOf(vpiModule, By("top.m.g.u.h")), Names{"v"});
  EXPECT_STREQ(vpi_get_str(vpiFullName, By("top.m.g.u.h.v")), "top.m.g.u.h.v");
  vpiHandle i = Named(vpiPort, By("top.m.g.u.h.v"), "i");
  ASSERT_NE(i, nullptr);
  ExpectSame(vpi_handle(vpiLowConn, i), "top.m.g.u.h.v.i");
  ExpectSame(vpi_handle(vpiHighConn, i), "top.m.g.u.h.w");
}

TEST_F(GenBlockInstancesBelowTheTop, ALoopsInstancesInASecondTopAreReached) {
  RunAllTops(
      "module leaf(input wire i); endmodule\n"
      "module one; endmodule\n"
      "module two;\n"
      "  for (genvar k = 0; k < 2; k++) begin : g\n"
      "    wire w;\n"
      "    leaf u(.i(w));\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(NamesOf(vpiModule, By("two")), Names{});
  for (const std::string kBlock : {"two.g[0]", "two.g[1]"}) {
    EXPECT_EQ(NamesOf(vpiModule, By(kBlock)), Names{"u"}) << kBlock;
    vpiHandle i = Named(vpiPort, By(kBlock + ".u"), "i");
    ASSERT_NE(i, nullptr) << kBlock;
    ExpectSame(vpi_handle(vpiLowConn, i), kBlock + ".u.i");
    ExpectSame(vpi_handle(vpiHighConn, i), kBlock + ".w");
  }
}

}  // namespace
}  // namespace delta
