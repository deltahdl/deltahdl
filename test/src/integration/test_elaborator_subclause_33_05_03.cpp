#include <gtest/gtest.h>

#include <filesystem>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "elaborator/rtlir.h"
#include "elaborator/separate_compilation_bind.h"
#include "fixture_diagnosed.h"
#include "fixture_scratch_dir.h"
#include "helpers_reported_error.h"
#include "parser/precompiled_library.h"

using namespace delta;

namespace {

struct BindFromFiles {
  ScratchDir tmp;
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag{mgr};
  SeparateCompilationBinder binder{mgr, arena, diag};

  bool ReportedNoCellsFrom(const std::filesystem::path& path) {
    return ReportedError(diag.Diagnostics(),
                         "no cells read from library '" + path.string() + "'",
                         0, "");
  }
};

TEST(SeparateCompilationFiles, ADesignIsBoundOutOfTheFilesThatHoldItsCells) {
  BindFromFiles h;
  const auto kRtl = h.tmp.dir / "rtlLib.dpl";
  const auto kGate = h.tmp.dir / "gateLib.dpl";
  ASSERT_TRUE(
      PrecompiledLibrary::Save("module leaf;\nendmodule\n", "gateLib", kGate));
  ASSERT_TRUE(PrecompiledLibrary::Save("module mid;\n  leaf l();\nendmodule\n",
                                       "rtlLib", kRtl));
  ASSERT_TRUE(PrecompiledLibrary::Save("module top;\n  mid m();\nendmodule\n",
                                       "rtlLib", kRtl));
  ASSERT_TRUE(h.binder.LoadLibrary(kRtl));
  ASSERT_TRUE(h.binder.LoadLibrary(kGate));
  const RtlirDesign* design = h.binder.Bind({"top"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
  EXPECT_TRUE(design->all_modules.contains("mid"));
  EXPECT_TRUE(design->all_modules.contains("leaf"));
}

TEST(SeparateCompilationFiles, AFileThatDoesNotExistIsReported) {
  BindFromFiles h;
  const auto kMissing = h.tmp.dir / "does_not_exist.dpl";
  EXPECT_FALSE(h.binder.LoadLibrary(kMissing));
  EXPECT_TRUE(h.ReportedNoCellsFrom(kMissing));
}

TEST(SeparateCompilationFiles, AFileThatIsNoCompiledFormIsReported) {
  BindFromFiles h;
  const auto kAlien = h.tmp.Write("alien.bin", "not a precompiled library");
  EXPECT_FALSE(h.binder.LoadLibrary(kAlien));
  EXPECT_TRUE(h.ReportedNoCellsFrom(kAlien));
}

}  // namespace
