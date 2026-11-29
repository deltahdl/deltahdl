#include <gtest/gtest.h>

#include <fstream>
#include <string>

#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(Coverage, GetCoverageSyscallAveragesCoverpointItemsEndToEnd) {
  std::string path = testing::TempDir() + "delta_cov_19_11_avg.txt";
  {
    std::ofstream out(path);
    out << "CG cg 1\n"
        << "CP full\n"
        << "BIN b0 0 1\n"
        << "BIN b1 1 1\n"
        << "CP empty\n"
        << "BIN c0 0 0\n"
        << "BIN c1 1 0\n";
  }
  const std::string kSrc =
      "module t;\n"
      "  real cov;\n"
      "  initial begin\n"
      "    $load_coverage_db(\"" +
      path +
      "\");\n"
      "    cov = $get_coverage();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_DOUBLE_EQ(RunAndGetReal(kSrc, "cov"), 50.0);
}

}  // namespace
