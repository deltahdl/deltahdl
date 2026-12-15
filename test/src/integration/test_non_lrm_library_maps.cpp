#include <gtest/gtest.h>

#include <filesystem>
#include <string>
#include <utility>
#include <vector>

#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "driver/library_maps.h"
#include "fixture_scratch_dir.h"
#include "parser/library_map.h"

using namespace delta;

namespace {

struct MapLoad {
  SourceManager mgr;
  LibraryMap map;
  bool loaded = false;
  std::string err;

  explicit MapLoad(std::vector<std::string> map_files = {}) {
    CliOptions opts;
    opts.library_map_files = std::move(map_files);
    testing::internal::CaptureStderr();
    loaded = LoadLibraryMaps(opts, mgr, map);
    err = testing::internal::GetCapturedStderr();
  }
};

TEST(DefaultLibraryMap, IsLoadedFromTheWorkingDirectory) {
  ScratchWorkingDir tmp;
  tmp.Write("lib.map", "library rtlLib *.v;\n");
  const MapLoad kLoad;
  EXPECT_TRUE(kLoad.loaded);
  EXPECT_EQ(kLoad.err, "");
  EXPECT_EQ(kLoad.map.LibraryForFile((tmp.dir / "a.v").string()), "rtlLib");
}

TEST(DefaultLibraryMap, MayBeAbsent) {
  const ScratchWorkingDir kTmp;
  const MapLoad kLoad;
  EXPECT_TRUE(kLoad.loaded);
  EXPECT_EQ(kLoad.err, "");
}

TEST(DefaultLibraryMap, ThatCannotBeLookedForStopsTheRun) {
  const ScratchWorkingDir kTmp;
  std::filesystem::create_symlink("lib.map", "lib.map");
  const MapLoad kLoad;
  EXPECT_FALSE(kLoad.loaded);
  EXPECT_EQ(kLoad.err,
            "error: cannot look for library map file lib.map: Too many levels "
            "of symbolic links\n");
}

TEST(NamedLibraryMap, IsLoadedInPlaceOfTheOneInTheWorkingDirectory) {
  ScratchWorkingDir tmp;
  tmp.Write("lib.map", "library rtlLib *.v;\n");
  tmp.Write("named.map", "library gateLib *.v;\n");
  const MapLoad kLoad({"named.map"});
  EXPECT_TRUE(kLoad.loaded);
  EXPECT_EQ(kLoad.err, "");
  EXPECT_EQ(kLoad.map.LibraryForFile((tmp.dir / "a.v").string()), "gateLib");
}

TEST(NamedLibraryMap, ThatCannotBeReadIsReportedAndStopsTheRun) {
  const ScratchWorkingDir kTmp;
  const std::string kMap = (kTmp.dir / "absent.map").string();
  const MapLoad kLoad({kMap});
  EXPECT_FALSE(kLoad.loaded);
  EXPECT_EQ(kLoad.err, "error: cannot open library map file " + kMap +
                           ": No such file or directory\n");
}

}  // namespace
