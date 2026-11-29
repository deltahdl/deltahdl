#include <gtest/gtest.h>

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <string>

#include "common/arena.h"
#include "fixture_preprocessor.h"
#include "helpers_include_test_dir.h"
#include "helpers_preprocess_and_parse_under_path.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

TEST(Preprocessor, Line_IncludeSavesAndRestores) {
  std::string tmp_dir = "/tmp/deltahdl_test_22_12_save";
  std::string inc_path = tmp_dir + "/stub.svh";
  std::filesystem::create_directories(tmp_dir);
  {
    std::ofstream ofs(inc_path);
    ofs << "// included\n";
  }

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);
  auto result = Preprocess(
      "`__LINE__\n"
      "`include \"stub.svh\"\n"
      "`__LINE__\n",
      f, cfg);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find('1'), std::string::npos);
  EXPECT_NE(result.find('3'), std::string::npos);

  std::remove(inc_path.c_str());
  std::filesystem::remove_all(tmp_dir);
}

TEST(Preprocessor, Line_IncludeFileResetsLineCountToOne) {
  std::string tmp_dir = "/tmp/deltahdl_test_22_12_reset";
  std::string inc_path = tmp_dir + "/counted.svh";
  std::filesystem::create_directories(tmp_dir);
  {
    std::ofstream ofs(inc_path);
    ofs << "// pad a\n// pad b\n`__LINE__\n";
  }

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);
  auto result = Preprocess(
      "wire a;\n"
      "`include \"counted.svh\"\n",
      f, cfg);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find('3'), std::string::npos);
  EXPECT_EQ(result.find('4'), std::string::npos);

  std::remove(inc_path.c_str());
  std::filesystem::remove_all(tmp_dir);
}

TEST(Preprocessor, Line_LibrarySearchUnaffectedByOverride) {
  std::string tmp_dir = "/tmp/deltahdl_test_22_12_lib";
  std::string inc_path = tmp_dir + "/real.svh";
  std::filesystem::create_directories(tmp_dir);
  {
    std::ofstream ofs(inc_path);
    ofs << "wire from_real_file;\n";
  }

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);
  auto result = Preprocess(
      "`line 100 \"phantom_path_that_does_not_exist.sv\" 0\n"
      "`include \"real.svh\"\n",
      f, cfg);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("from_real_file"), std::string::npos);

  std::remove(inc_path.c_str());
  std::filesystem::remove_all(tmp_dir);
}

TEST(Preprocessor, ReportBelowAnIncludeStandsAtTheIncludingFilesOwnLine) {
  std::string tmp_dir = "/tmp/deltahdl_test_22_12_origin";
  std::string inc_path = tmp_dir + "/pad.svh";
  std::filesystem::create_directories(tmp_dir);
  {
    std::ofstream ofs(inc_path);
    ofs << "// pad a\n// pad b\n// pad c\n";
  }

  PreprocFixture f;
  Arena arena;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);
  PreprocessAndParseUnder("top.sv",
                          "`include \"pad.svh\"\n"
                          "module m;\n"
                          "endmodule\n"
                          "%\n",
                          f, arena, cfg);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expected top-level declaration", 7, "3.12.1"));
  EXPECT_EQ(FirstErrorLocation(f), "top.sv:4:1");

  std::remove(inc_path.c_str());
  std::filesystem::remove_all(tmp_dir);
}

static std::string WithIncludeDir(const std::string& src,
                                  const IncludeTestDir& dir,
                                  PreprocFixture& f) {
  PreprocConfig cfg;
  cfg.include_dirs.push_back(dir.dir.string());
  return Preprocess(src, f, cfg);
}

TEST(Preprocessor, Line_InsideAnIncludedFileRenamesTheRestOfThatFile) {
  IncludeTestDir dir;
  dir.WriteFile("named.svh",
                "`line 50 \"fake.svh\" 0\n"
                "inner `__FILE__ `__LINE__\n");
  PreprocFixture f;
  auto out = WithIncludeDir("`include \"named.svh\"\n", dir, f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("inner \"fake.svh\" 50"), std::string::npos) << out;
}

TEST(Preprocessor, Line_RestoredAfterAnIncludeWhenSetBeforeIt) {
  IncludeTestDir dir;
  dir.WriteFile("plain.svh", "// plain\n");
  PreprocFixture f;
  auto out = WithIncludeDir(
      "`line 100 \"over.v\" 0\n"
      "`include \"plain.svh\"\n"
      "after `__FILE__ `__LINE__\n",
      dir, f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("after \"over.v\" 101"), std::string::npos) << out;
}

TEST(Preprocessor, Line_NestedIncludeRestoresTheOuterIncludedFile) {
  IncludeTestDir dir;
  dir.WriteFile("b.svh", "// inner\n");
  auto outer = dir.WriteFile("a.svh",
                             "// outer\n"
                             "`include \"b.svh\"\n"
                             "outer `__FILE__ `__LINE__\n");
  PreprocFixture f;
  auto out = WithIncludeDir("`include \"a.svh\"\n", dir, f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("outer \"" + outer.string() + "\" 3"), std::string::npos)
      << out;
}

TEST(Preprocessor, DISABLED_Line_SetInsideAnIncludeIsUndoneWhenTheIncludeEnds) {
  IncludeTestDir dir;
  dir.WriteFile("sets.svh",
                "`line 70 \"inner.svh\" 0\n"
                "// body\n");
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, [&] {
    PreprocConfig cfg;
    cfg.include_dirs.push_back(dir.dir.string());
    return cfg;
  }());
  auto fid = f.mgr.AddFile("top.sv",
                           "`include \"sets.svh\"\n"
                           "after `__FILE__ `__LINE__\n");
  auto out = pp.Preprocess(fid);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("after \"top.sv\" 2"), std::string::npos) << out;
}

TEST(Preprocessor, DISABLED_Line_AnIncludedFileTakesItsOwnNameAndLineOne) {
  IncludeTestDir dir;
  auto inc = dir.WriteFile("own.svh", "inside `__FILE__ `__LINE__\n");
  PreprocFixture f;
  auto out = WithIncludeDir(
      "`line 300 \"over.sv\" 0\n"
      "`include \"own.svh\"\n",
      dir, f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("inside \"" + inc.string() + "\" 1"), std::string::npos)
      << out;
}

TEST(Preprocessor, Line_NamingAnotherDirectoryLeavesIncludeSearchAlone) {
  IncludeTestDir dir;
  dir.WriteFile("real/x.svh", "from_the_real_directory\n");
  auto other = dir.WriteFile("other/x.svh", "from_the_named_directory\n");
  const std::string kTopText = "`line 1 \"" +
                               (other.parent_path() / "top.sv").string() +
                               "\" 0\n`include \"x.svh\"\n";
  auto top = dir.WriteFile("real/top.sv", kTopText);
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = pp.Preprocess(f.mgr.AddFile(top.string(), kTopText));
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("from_the_real_directory"), std::string::npos) << out;
  EXPECT_EQ(out.find("from_the_named_directory"), std::string::npos) << out;
}
