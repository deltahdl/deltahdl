#include <gtest/gtest.h>
#include <unistd.h>

#include <algorithm>
#include <filesystem>
#include <string>

#include "fixture_preprocessor.h"
#include "helpers_temp_file.h"
#include "preprocessor/preprocessor.h"

using namespace delta;
namespace fs = std::filesystem;

namespace {

struct CelldefineUnitDir {
  fs::path dir;

  CelldefineUnitDir() {
    dir = fs::temp_directory_path() /
          ("delta_celldefine_" + std::to_string(getpid()));
    fs::create_directories(dir);
  }

  ~CelldefineUnitDir() { fs::remove_all(dir); }

  void WriteFile(const std::string& rel_path, const std::string& content) {
    auto full = dir / rel_path;
    fs::create_directories(full.parent_path());
    SeedFile(full.string(), content);
  }
};

bool IsTaggedAsCell(const Preprocessor& pp, const std::string& name) {
  const auto& cells = pp.CellModuleNames();
  return std::find(cells.begin(), cells.end(), name) != cells.end();
}

TEST(CelldefinePreprocessing, TagsModuleArrivingThroughInclude) {
  CelldefineUnitDir tmp;
  tmp.WriteFile("cell_body.svh",
                "module included_cell;\n"
                "endmodule\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile(tmp.dir / "top.sv",
                           "`celldefine\n"
                           "`include \"cell_body.svh\"\n"
                           "`endcelldefine\n"
                           "module outside_cell;\n"
                           "endmodule\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "included_cell"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "outside_cell"));
}

TEST(CelldefinePreprocessing, RegionOpenedInsideIncludeReachesIncluder) {
  CelldefineUnitDir tmp;
  tmp.WriteFile("open_cell.svh", "`celldefine\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile(tmp.dir / "top.sv",
                           "`include \"open_cell.svh\"\n"
                           "module after_include;\n"
                           "endmodule\n"
                           "`endcelldefine\n"
                           "module after_end;\n"
                           "endmodule\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(IsTaggedAsCell(pp, "after_include"));
  EXPECT_FALSE(IsTaggedAsCell(pp, "after_end"));
}

}  // namespace
