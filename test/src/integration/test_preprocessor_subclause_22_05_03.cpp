#include <gtest/gtest.h>
#include <unistd.h>

#include <filesystem>
#include <string>

#include "fixture_preprocessor.h"
#include "helpers_temp_file.h"
#include "preprocessor/preprocessor.h"

using namespace delta;
namespace fs = std::filesystem;

struct UndefineAllUnitDir {
  fs::path dir;

  UndefineAllUnitDir() {
    dir = fs::temp_directory_path() /
          ("delta_undefineall_" + std::to_string(getpid()));
    fs::create_directories(dir);
  }

  ~UndefineAllUnitDir() { fs::remove_all(dir); }

  void WriteFile(const std::string& rel_path, const std::string& content) {
    auto full = dir / rel_path;
    fs::create_directories(full.parent_path());
    SeedFile(full.string(), content);
  }
};

TEST(UndefineAllPreprocessing, UndefineAllRemovesMacroDefinedInIncludedFile) {
  UndefineAllUnitDir tmp;
  tmp.WriteFile("defs.svh", "`define FROM_INCLUDE 1\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile(tmp.dir / "top.sv",
                           "`include \"defs.svh\"\n"
                           "`ifdef FROM_INCLUDE\n"
                           "before_visible\n"
                           "`endif\n"
                           "`undefineall\n"
                           "`ifdef FROM_INCLUDE\n"
                           "after_visible\n"
                           "`endif\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("before_visible"), std::string::npos);
  EXPECT_EQ(result.find("after_visible"), std::string::npos);
}

TEST(UndefineAllPreprocessing, UndefineAllInsideIncludedFileRemovesOuterMacro) {
  UndefineAllUnitDir tmp;
  tmp.WriteFile("wipe.svh", "`undefineall\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile(tmp.dir / "top.sv",
                           "`define FROM_OUTER 1\n"
                           "`include \"wipe.svh\"\n"
                           "`ifdef FROM_OUTER\n"
                           "outer_visible\n"
                           "`endif\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(result.find("outer_visible"), std::string::npos);
}
