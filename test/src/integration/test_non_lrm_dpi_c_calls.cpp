#include <gtest/gtest.h>

#include <string>

#include "fixture_environment_variable.h"
#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"
#include "helpers_compiler_script.h"
#include "helpers_dpi_c_binding.h"
#include "helpers_reported_error.h"
#include "simulator/dpi_binding.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

constexpr const char* kNotBuilt =
    "the calls into C of the design's imported subroutines could not be "
    "built: ";

constexpr const char* kImportCalled =
    "module t;\n"
    "  import \"DPI-C\" function int abs(input int a);\n"
    "  int r;\n"
    "  initial r = abs(-7);\n"
    "endmodule\n";

constexpr const char* kExported =
    "module t;\n"
    "  export \"DPI-C\" function seven;\n"
    "  function int seven(); return 7; endfunction\n"
    "endmodule\n";

int Magnitude(int a) { return a < 0 ? -a : a; }

std::string CompilerLeavingOut(ScratchDir& scratch, const std::string& name) {
  return CompilerScript(scratch, "sed 's/" + name +
                                     "/renamed/' \"$5\" > \"$5.kept\"\n"
                                     "mv \"$5.kept\" \"$5\"\n"
                                     "exec cc \"$@\"\n");
}

void ExpectTheCallIsBoundToNothing(SimFixture& f) {
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "imported subroutine 'abs' is bound to no foreign "
                            "implementation: its call into C could not be "
                            "built",
                            4, "35.5.4"));
}

TEST(DpiCCalls, ACallTheLibraryLeavesOutIsNotBound) {
  ScratchDir tmp;
  SimFixture f;
  RunWithImportsBound(kImportCalled, f, {{"abs", CAddress(&Magnitude)}},
                      "dpi_c_calls_no_trampoline",
                      CompilerLeavingOut(tmp, "deltahdl_dpi_trampoline_0"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            kNotBuilt + std::string("the library built defines "
                                                    "no deltahdl_dpi_"
                                                    "trampoline_0"),
                            0, ""));
  ExpectTheCallIsBoundToNothing(f);
}

TEST(DpiCCalls, AnExportEntryTheLibraryLeavesOutIsReported) {
  ScratchDir tmp;
  SimFixture f;
  RunWithImportsBound(kExported, f, {}, "dpi_c_calls_no_export_entry",
                      CompilerLeavingOut(tmp, "deltahdl_dpi_set_export_entry"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            kNotBuilt + std::string("the library built defines "
                                                    "no deltahdl_dpi_set_"
                                                    "export_entry"),
                            0, ""));
}

void RunBoundAsARunBinds(const char* source, SimFixture& f) {
  auto* design = ElaborateSrc(source, f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  BindDesignDpiImports(f.ctx);
  f.scheduler.Run();
}

TEST(DpiCCalls, NoFolderForTemporaryFilesIsReported) {
  const EnvironmentVariable kTmpDir("TMPDIR", "/deltahdl/no/such/folder");
  SimFixture f;
  RunBoundAsARunBinds(kImportCalled, f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      kNotBuilt + std::string("cannot find the folder for temporary files: "),
      0, ""));
  ExpectTheCallIsBoundToNothing(f);
}

TEST(DpiCCalls, NoFolderIsLookedForWhenThereIsNoCallToBuild) {
  const EnvironmentVariable kTmpDir("TMPDIR", "/deltahdl/no/such/folder");
  SimFixture f;
  RunBoundAsARunBinds(
      "module t;\n"
      "  import \"DPI-C\" function int deltahdl_defined_nowhere(int a);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

}  // namespace
