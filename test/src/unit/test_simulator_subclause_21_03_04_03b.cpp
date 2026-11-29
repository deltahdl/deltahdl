#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ScanfDestinations, IntegerCodesIntoUnpackedAggregatesAreRefused) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct {int a; int b;} s_t;\n"
      "  typedef union {int a; byte b;} u_t;\n"
      "  s_t s; u_t u; int q[$]; int aa[int];\n"
      "  integer c;\n"
      "  initial begin\n"
      "    c = $sscanf(\"5\", \"%d\", s);\n"
      "    c = $sscanf(\"5\", \"%u\", u);\n"
      "    c = $sscanf(\"5\", \"%d\", q);\n"
      "    c = $sscanf(\"5\", \"%h\", aa);\n"
      "    $display(\"%0d %0d %0d\", s.a, q.size(), aa.num());\n"
      "  end\n"
      "endmodule\n",
      f);
  for (int line : {7, 8, 9, 10}) {
    EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                                "may not read into unpacked aggregate", line,
                                "21.3.4.3"))
        << line;
  }
  EXPECT_EQ(out, "0 0 0\n");
}

TEST(ScanfDestinations, UnformattedCodesReadAStringOfBytesThroughSscanf) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  reg [31:0] u;\n"
      "  logic [31:0] z;\n"
      "  integer n, m;\n"
      "  initial begin\n"
      "    n = $sscanf(32'h11223344, \"%u\", u);\n"
      "    m = $sscanf(64'h11223344_03010101, \"%z\", z);\n"
      "    $display(\"%0d %0d %0d %0d\", n, u == 32'h44332211, m,\n"
      "             z === 32'b0100_010z_0011_001x_0010_001z_0001_00zx);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1 1 1\n");
}

TEST(ScanfDestinations, SscanfTreatsTheSameNulAsWhiteSpace) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  integer n, a = 0, b = 99;\n"
      "  initial begin\n"
      "    n = $sscanf(24'h370038, \"%d %d\", a, b);\n"
      "    $display(\"%0d %0d %0d\", n, a, b);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 7 8\n");
}

TEST(ScanfDestinations, DISABLED_ShortrealDestinationOverflowBecomesInfinity) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  shortreal a, b, c, d;\n"
      "  integer n;\n"
      "  initial begin\n"
      "    n = $sscanf(\"1e39 -1e39 1e400 -1e400\", \"%f %f %f %f\", a, b, c, "
      "d);\n"
      "    $display(\"%0d %g %g %g %g\", n, a, b, c, d);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4 inf -inf inf -inf\n");
}

TEST(ScanfDestinations, RealtimeDestinationOverflowBecomesInfinity) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  realtime a, b;\n"
      "  integer n;\n"
      "  initial begin\n"
      "    n = $sscanf(\"1e400 -1e400\", \"%f %f\", a, b);\n"
      "    $display(\"%0d %g %g\", n, a, b);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 inf -inf\n");
}

}  // namespace
