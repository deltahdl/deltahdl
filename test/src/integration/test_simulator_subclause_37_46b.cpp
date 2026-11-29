#include <gtest/gtest.h>

#include <fstream>
#include <ios>
#include <string>

#include "fixture_drivers_and_loads_of_every_net.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

TEST_F(DriversAndLoadsOfEveryNet, AnInterconnectArraysLoadIsADelayTermOnIt) {
  const std::string kSdf = "/tmp/delta_c37_46_interconnect_array.sdf";
  std::ofstream(kSdf, std::ios::trunc)
      << "(DELAYFILE (CELL (CELLTYPE \"top\") (INSTANCE top) (DELAY "
         "(ABSOLUTE (PORT r/i (3))))))";
  Run("module drv(output logic o); assign o = 1'b1; endmodule\n"
      "module rcv(input logic i); endmodule\n"
      "module top; interconnect ic [2];\n"
      "  drv d(ic[0]);\n"
      "  rcv r(ic[0]);\n"
      "  initial $sdf_annotate(\"" +
      kSdf +
      "\");\n"
      "endmodule\n");
  EXPECT_TRUE(Holds(KindsOf(vpiLoad, By("top.ic")), vpiDelayTerm));
}

}  // namespace
}  // namespace delta
