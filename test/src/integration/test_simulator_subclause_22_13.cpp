#include <gtest/gtest.h>

#include <cstdio>
#include <filesystem>
#include <fstream>

#include "fixture_simulator.h"
#include "helpers_preprocess_and_get.h"
#include "preprocessor/preprocessor.h"

TEST(FileAndLineMacroSimulation, IncludedFileLineValueEndToEnd) {
  std::string tmp_dir = "/tmp/dhl_22_13_sim_include";
  std::string inc_path = tmp_dir + "/incline.svh";
  std::filesystem::create_directories(tmp_dir);
  {
    std::ofstream ofs(inc_path);
    ofs << "// pad a\n"
        << "// pad b\n"
        << "// pad c\n"
        << "// pad d\n"
        << "initial result = `__LINE__;\n";
  }

  SimFixture f;
  auto fid = f.mgr.AddFile("<test>",
                           "module t;\n"
                           "  logic [31:0] result;\n"
                           "  `include \"incline.svh\"\n"
                           "endmodule\n");
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);
  Preprocessor pp(f.mgr, f.diag, cfg);
  auto result = RunPreprocessedSim(f, fid, "result", pp);
  EXPECT_EQ(result, 5u);

  std::remove(inc_path.c_str());
  std::remove(tmp_dir.c_str());
}
