#include <gtest/gtest.h>

#include <filesystem>
#include <string>

#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "driver/library_maps.h"
#include "fixture_scratch_dir.h"
#include "parser/library_map.h"

using namespace delta;

namespace {

struct DefaultMapLoad {
  SourceManager mgr;
  LibraryMap map;
  bool loaded = false;
  std::string err;

  DefaultMapLoad() {
    testing::internal::CaptureStderr();
    loaded = LoadLibraryMaps(CliOptions{}, mgr, map);
    err = testing::internal::GetCapturedStderr();
  }
};

TEST(DefaultLibraryMap, IsLoadedFromTheWorkingDirectory) {
  ScratchWorkingDir tmp;
  tmp.Write("lib.map", "library rtlLib *.v;\n");
  const DefaultMapLoad kLoad;
  EXPECT_TRUE(kLoad.loaded);
  EXPECT_EQ(kLoad.err, "");
  EXPECT_EQ(kLoad.map.LibraryForFile((tmp.dir / "a.v").string()), "rtlLib");
}

TEST(DefaultLibraryMap, MayBeAbsent) {
  const ScratchWorkingDir kTmp;
  const DefaultMapLoad kLoad;
  EXPECT_TRUE(kLoad.loaded);
  EXPECT_EQ(kLoad.err, "");
}

TEST(DefaultLibraryMap, ThatCannotBeLookedForStopsTheRun) {
  const ScratchWorkingDir kTmp;
  std::filesystem::create_symlink("lib.map", "lib.map");
  const DefaultMapLoad kLoad;
  EXPECT_FALSE(kLoad.loaded);
  EXPECT_EQ(kLoad.err,
            "error: cannot look for library map file lib.map: Too many levels "
            "of symbolic links\n");
}

}  // namespace
