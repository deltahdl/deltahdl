#include <gtest/gtest.h>
#include <unistd.h>

#include <filesystem>
#include <string>
#include <utility>

#include "fixture_simulator.h"
#include "helpers_preprocess_and_get.h"
#include "helpers_temp_file.h"
#include "preprocessor/preprocessor.h"

namespace fs = std::filesystem;

struct KeywordSimIncludeDir {
  fs::path dir;

  KeywordSimIncludeDir() {
    dir = fs::temp_directory_path() /
          ("delta_kwsim_22_14_" + std::to_string(getpid()));
    fs::create_directories(dir);
  }

  ~KeywordSimIncludeDir() { fs::remove_all(dir); }

  void Write(const std::string& name, const std::string& content) {
    SeedFile((dir / name).string(), content);
  }
};

TEST(KeywordVersionSimulation, RegionReachesIntoIncludedFile) {
  KeywordSimIncludeDir tmp;
  tmp.Write("driver.svh",
            "module driver (output reg [7:0] o);\n"
            "  wire logic;\n"
            "  initial o = 8'd57;\n"
            "endmodule\n");

  SimFixture f;
  auto fid = f.mgr.AddFile("<test>",
                           "`begin_keywords \"1364-2001\"\n"
                           "`include \"driver.svh\"\n"
                           "`end_keywords\n"
                           "module t;\n"
                           "  logic [7:0] result;\n"
                           "  driver d (.o(result));\n"
                           "endmodule\n");

  PreprocConfig config;
  config.include_dirs.push_back(tmp.dir.string());
  Preprocessor pp(f.mgr, f.diag, std::move(config));
  auto result = RunPreprocessedSim(f, fid, "result", pp);
  pp.ReportUnterminatedKeywordRegions();
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(result, 57u);
}
