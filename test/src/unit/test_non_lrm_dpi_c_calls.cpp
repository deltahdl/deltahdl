#include <gtest/gtest.h>

#include "fixture_environment_variable.h"
#include "fixture_simulator.h"
#include "simulator/dpi_binding.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(DpiCCalls, NoFolderIsLookedForWhenThereIsNoCallToBuild) {
  const EnvironmentVariable kTmpDir("TMPDIR", "/deltahdl/no/such/folder");
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  import \"DPI-C\" function int deltahdl_defined_nowhere(int a);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  ASSERT_NE(f.ctx.GetDpiRuntime(), nullptr);
  BindDesignDpiImports(f.ctx);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

}  // namespace
