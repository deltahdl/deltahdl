#include <gtest/gtest.h>

#include <filesystem>
#include <string>

#include "helpers_preprocessed_design_run.h"
#include "helpers_temp_file.h"

namespace fs = std::filesystem;

namespace {

struct IncludeTestDir {
  fs::path dir;

  explicit IncludeTestDir(const std::string& name) {
    dir = fs::temp_directory_path() / ("delta_protect_sim_34_04_" + name);
    fs::create_directories(dir);
  }

  ~IncludeTestDir() { fs::remove_all(dir); }

  std::string WriteBody(const std::string& content) {
    SeedFile((dir / "body.svh").string(), content);
    return (dir / "top.sv").string();
  }
};

TEST(ProtectPragmaDirectivesSimulation, ARegionMayCloseInsideAnIncludedFile) {
  IncludeTestDir tmp("region_into_include");
  std::string body =
      "  initial result = 42;\n"
      "`pragma protect end\n"
      "endmodule\n";
  std::string src =
      "module t;\n"
      "  int result = 1;\n"
      "`pragma protect begin\n"
      "`include \"body.svh\"\n";

  DesignRun run(tmp.WriteBody(body), src);
  EXPECT_FALSE(run.f.diag.HasErrors());
  EXPECT_EQ(run.result, 42U);
}

TEST(ProtectPragmaDirectivesSimulation, ARegionMayOpenInsideAnIncludedFile) {
  IncludeTestDir tmp("region_out_of_include");
  std::string body =
      "module t;\n"
      "  int result = 1;\n"
      "`pragma protect begin\n"
      "  initial result = 42;\n";
  std::string src =
      "`include \"body.svh\"\n"
      "`pragma protect end\n"
      "endmodule\n";

  DesignRun run(tmp.WriteBody(body), src);
  EXPECT_FALSE(run.f.diag.HasErrors());
  EXPECT_EQ(run.result, 42U);
}

}  // namespace
