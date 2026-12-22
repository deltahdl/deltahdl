#include <fcntl.h>
#include <gtest/gtest.h>
#include <sys/resource.h>
#include <unistd.h>

#include <filesystem>
#include <string>
#include <system_error>

#include "fixture_file_size_limit.h"
#include "fixture_scratch_dir.h"
#include "helpers_captured_output.h"
#include "helpers_temp_file.h"
#include "parser/precompiled_library.h"

using namespace delta;
namespace fs = std::filesystem;

namespace {

TEST(SeparateCompilationTool, CompiledFormPersistsOnFilesystem) {
  ScratchDir tmp;
  auto path = tmp.dir / "rtlLib.dpl";
  ASSERT_TRUE(
      PrecompiledLibrary::Save("module child;\n"
                               "endmodule\n",
                               "rtlLib", path));
  ASSERT_TRUE(fs::exists(path));
  EXPECT_GT(fs::file_size(path), 0u);
}

TEST(SeparateCompilationTool, SaveFailsWhenLocationUnwritable) {
  ScratchDir tmp;
  auto path = tmp.dir / "missing_subdir" / "rtlLib.dpl";
  EXPECT_FALSE(
      PrecompiledLibrary::Save("module child;\n"
                               "endmodule\n",
                               "rtlLib", path));
  std::error_code ec;
  EXPECT_FALSE(fs::exists(path, ec));
}

constexpr const char* kLeaf = "module leaf;\nendmodule\n";

struct LeafSave {
  bool saved;
  std::string printed;
};

LeafSave SaveLeaf(const fs::path& path) {
  CaptureStderr();
  const bool kSaved = PrecompiledLibrary::Save(kLeaf, "rtlLib", path);
  return {kSaved, GetCapturedStderr()};
}

LeafSave SaveLeafWithinBytes(const fs::path& path, rlim_t bytes) {
  const FileSizeLimit kLimit(bytes);
  return SaveLeaf(path);
}

TEST(SeparateCompilationTool, SaveFailsWhenTheFileHeldCannotBeMeasured) {
  ScratchDir tmp;
  auto path = tmp.dir / "rtlLib.dpl";
  fs::create_symlink(path.filename(), path);
  const LeafSave kSave = SaveLeaf(path);
  EXPECT_FALSE(kSave.saved);
  EXPECT_EQ(kSave.printed, "error: cannot read the size of " + path.string() +
                               ": Too many levels of symbolic links\n");
}

TEST(SeparateCompilationTool, FailedFirstSaveLeavesNoFile) {
  ScratchDir tmp;
  auto path = tmp.dir / "rtlLib.dpl";
  const LeafSave kSave = SaveLeafWithinBytes(path, 4);
  EXPECT_FALSE(kSave.saved);
  EXPECT_EQ(kSave.printed, "");
  EXPECT_FALSE(fs::exists(path));
}

TEST(SeparateCompilationTool, FailedLaterSaveKeepsWhatTheFileHeld) {
  ScratchDir tmp;
  auto path = tmp.dir / "rtlLib.dpl";
  ASSERT_TRUE(PrecompiledLibrary::Save(kLeaf, "rtlLib", path));
  const std::string kHeld = SlurpFile(path.string());
  const LeafSave kSave = SaveLeafWithinBytes(path, kHeld.size() + 4);
  EXPECT_FALSE(kSave.saved);
  EXPECT_EQ(kSave.printed, "");
  EXPECT_EQ(SlurpFile(path.string()), kHeld);
}

TEST(SeparateCompilationTool, RecordThatCannotBeTakenBackOutIsReported) {
  ScratchDir tmp;
  const int kOpen =
      ::open((tmp.dir / "rtlLib.dpl").c_str(), O_RDWR | O_CREAT, 0600);
  ASSERT_GE(kOpen, 0);
  const std::string kPath = "/dev/fd/" + std::to_string(kOpen);
  const LeafSave kSave = SaveLeafWithinBytes(kPath, 4);
  EXPECT_FALSE(kSave.saved);
  EXPECT_EQ(kSave.printed, "error: cannot take a partial record out of " +
                               kPath + ": Operation not permitted\n");
  ::close(kOpen);
}

}  // namespace
