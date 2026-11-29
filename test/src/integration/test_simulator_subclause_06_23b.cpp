#include <gtest/gtest.h>

#include <filesystem>
#include <string>
#include <system_error>

#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(TypeOperandUnevaluatedSim, FopenOpensNoFile) {
  namespace fs = std::filesystem;
  const std::string kPath =
      (fs::temp_directory_path() / "deltahdl_type_operand_fopen").string();
  std::error_code ec;
  fs::remove(kPath, ec);
  const std::string kSrc =
      "module t;\n"
      "  int d;\n"
      "  initial d = type($fopen(\"" +
      kPath +
      "\", \"w\"))'(16'h00F0);\n"
      "endmodule\n";
  RunAndGet(kSrc, "d");
  EXPECT_FALSE(fs::exists(kPath));
  fs::remove(kPath, ec);
}

}  // namespace
