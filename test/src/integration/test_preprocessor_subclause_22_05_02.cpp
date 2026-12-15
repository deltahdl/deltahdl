#include <gtest/gtest.h>
#include <unistd.h>

#include <filesystem>
#include <string>

#include "fixture_preprocessor.h"
#include "helpers_temp_file.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

namespace {

struct UndefIncludeDir {
  std::filesystem::path dir;

  UndefIncludeDir() {
    dir = std::filesystem::temp_directory_path() /
          ("delta_undef_" + std::to_string(getpid()));
    std::filesystem::create_directories(dir);
  }

  ~UndefIncludeDir() { std::filesystem::remove_all(dir); }

  void WriteFile(const std::string& rel_path, const std::string& content) {
    SeedFile((dir / rel_path).string(), content);
  }
};

}  // namespace

TEST(UndefPreprocessing, UndefRemovesMacroDefinedInAnIncludedFile) {
  UndefIncludeDir tmp;
  tmp.WriteFile("defs.svh", "`define FROM_INCLUDE 42\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile(tmp.dir / "top.sv",
                           "`include \"defs.svh\"\n"
                           "`undef FROM_INCLUDE\n"
                           "`ifdef FROM_INCLUDE\n"
                           "visible\n"
                           "`endif\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(result.find("visible"), std::string::npos);
}
