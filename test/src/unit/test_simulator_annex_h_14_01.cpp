#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_dpi_declared_import.h"
#include "simulator/dpi_runtime.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

TEST(DpiCompatibility, TheVersionStringTellsTheLevel) {
  EXPECT_STREQ(svDpiVersion(), "1800-2005");
}

TEST(DpiCompatibility, TheSpecStringSelectsThePassingSemantics) {
  EXPECT_EQ(DpiPassingSemanticsOfSpecString("DPI"),
            DpiPackedArgPassing::kSv31aReference);
  EXPECT_EQ(DpiPassingSemanticsOfSpecString("DPI-C"),
            DpiPackedArgPassing::kCanonical);
}

TEST(DpiCompatibility, ADesignsDeclarationsSelectTheirSemanticsPerFunction) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  import \"DPI\" function void legacy(input bit [7:0] v);\n"
      "  import \"DPI-C\" function void current(input bit [7:0] v);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* dpi = f.ctx.GetDpiRuntime();
  ASSERT_NE(dpi, nullptr);
  const DpiRtFunction* legacy = ImportNamed(*dpi, "legacy");
  ASSERT_NE(legacy, nullptr);
  EXPECT_EQ(legacy->packed_arg_passing, DpiPackedArgPassing::kSv31aReference);
  const DpiRtFunction* current = ImportNamed(*dpi, "current");
  ASSERT_NE(current, nullptr);
  EXPECT_EQ(current->packed_arg_passing, DpiPackedArgPassing::kCanonical);
}

}  // namespace
