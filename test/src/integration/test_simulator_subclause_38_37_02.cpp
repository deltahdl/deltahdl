#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_scratch_dir.h"
#include "simulator/foreign_code.h"
#include "simulator/shared_library.h"

namespace delta {
namespace {

constexpr std::string_view kStartupLibrary =
    "static int started = 0;\n"
    "static void count_start(void) { ++started; }\n"
    "void (*vlog_startup_routines[])(void) = {count_start, 0};\n"
    "int deltahdl_startup_count(void) { return started; }\n";

constexpr std::string_view kPlainLibrary =
    "int deltahdl_plain_marker(void) { return 1; }\n";

std::string BuiltLibrary(const ScratchDir& scratch, std::string_view name,
                         std::string_view source) {
  const std::string kBase = (scratch.dir / std::string(name)).string();
  const std::string kError = BuildCSharedLibrary(source, kBase, "cc");
  EXPECT_TRUE(kError.empty()) << kError;
  return kBase;
}

TEST(LoadedApplicationStartupRoutines, AreCalledWhenTheLibraryLoads) {
  ScratchDir scratch;
  const std::string kLibrary =
      BuiltLibrary(scratch, "deltahdl_startup_app", kStartupLibrary);
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  ASSERT_TRUE(ForeignCodeLoadLibraries({}, {kLibrary}, diag));
  auto* count =
      reinterpret_cast<int (*)()>(GlobalSymbol("deltahdl_startup_count"));
  ASSERT_NE(count, nullptr);
  EXPECT_EQ(count(), 1);
}

TEST(LoadedApplicationStartupRoutines, ALibraryWithoutTheArrayLoadsAsBefore) {
  ScratchDir scratch;
  const std::string kLibrary =
      BuiltLibrary(scratch, "deltahdl_plain_app", kPlainLibrary);
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  EXPECT_TRUE(ForeignCodeLoadLibraries({}, {kLibrary}, diag));
  EXPECT_TRUE(diag.Diagnostics().empty());
}

}  // namespace
}  // namespace delta
