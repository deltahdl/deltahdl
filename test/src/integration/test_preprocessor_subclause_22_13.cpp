#include <gtest/gtest.h>

#include <cstdio>
#include <filesystem>
#include <string>

#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "driver/protect_license_libraries.h"
#include "driver/source_units.h"
#include "fixture_diagnosed.h"
#include "fixture_preprocessor.h"
#include "fixture_scratch_dir.h"
#include "helpers_include_test_dir.h"
#include "helpers_temp_file.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

TEST(FileAndLineMacroPreprocessing, Include_ChangesFileAndLine) {
  std::string tmp_dir = "/tmp/deltahdl_test_22_13";
  std::string inc_path = tmp_dir + "/inc.svh";
  std::filesystem::create_directories(tmp_dir);
  SeedFile(inc_path, "`__FILE__\n`__LINE__\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);
  auto result = Preprocess("`include \"inc.svh\"\n", f, cfg);
  EXPECT_FALSE(f.diag.HasErrors());

  EXPECT_NE(result.find("inc.svh"), std::string::npos);

  EXPECT_NE(result.find('1'), std::string::npos);
  EXPECT_NE(result.find('2'), std::string::npos);

  std::remove(inc_path.c_str());
  std::remove(tmp_dir.c_str());
}

TEST(FileAndLineMacroPreprocessing, Include_RevertsAfterInclude) {
  std::string tmp_dir = "/tmp/deltahdl_test_22_13_revert";
  std::string inc_path = tmp_dir + "/empty.svh";
  std::filesystem::create_directories(tmp_dir);
  SeedFile(inc_path, "// included\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);

  auto result =
      Preprocess("`__FILE__\n`include \"empty.svh\"\n`__FILE__\n", f, cfg);
  EXPECT_FALSE(f.diag.HasErrors());

  size_t first = result.find("\"<test>\"");
  EXPECT_NE(first, std::string::npos);
  size_t second = result.find("\"<test>\"", first + 1);
  EXPECT_NE(second, std::string::npos);

  std::remove(inc_path.c_str());
  std::remove(tmp_dir.c_str());
}

TEST(FileAndLineMacroPreprocessing, File_IncludeShowsResolvedNotShortName) {
  std::string tmp_dir = "/tmp/deltahdl_test_22_13_resolved";
  std::string inc_path = tmp_dir + "/short.svh";
  std::filesystem::create_directories(tmp_dir);
  SeedFile(inc_path, "`__FILE__\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);
  auto result = Preprocess("`include \"short.svh\"\n", f, cfg);
  EXPECT_FALSE(f.diag.HasErrors());

  EXPECT_NE(result.find(tmp_dir), std::string::npos);

  std::remove(inc_path.c_str());
  std::remove(tmp_dir.c_str());
}

TEST(FileAndLineMacroPreprocessing, Include_LineExpandsToIncludedFileLine) {
  std::string tmp_dir = "/tmp/dhl_22_13_inner_line";
  std::string inc_path = tmp_dir + "/x.svh";
  std::filesystem::create_directories(tmp_dir);
  std::string padded;
  for (int i = 0; i < 6; ++i) padded += "// pad\n";
  padded += "`__LINE__\n";
  SeedFile(inc_path, padded);

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);
  auto result = Preprocess("`include \"x.svh\"\n", f, cfg);
  EXPECT_FALSE(f.diag.HasErrors());

  EXPECT_NE(result.find("\n7\n"), std::string::npos);

  std::remove(inc_path.c_str());
  std::remove(tmp_dir.c_str());
}

TEST(FileAndLineMacroPreprocessing, Include_LineRevertsWithLongInclude) {
  std::string tmp_dir = "/tmp/deltahdl_test_22_13_revert_long";
  std::string inc_path = tmp_dir + "/long.svh";
  std::filesystem::create_directories(tmp_dir);
  std::string padded;
  for (int i = 0; i < 50; ++i) {
    padded += "// padding ";
    padded += std::to_string(i);
    padded += '\n';
  }
  SeedFile(inc_path, padded);

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp_dir);

  auto result = Preprocess("`include \"long.svh\"\n`__LINE__\n", f, cfg);
  EXPECT_FALSE(f.diag.HasErrors());

  EXPECT_NE(result.find("\n2\n"), std::string::npos);
  EXPECT_EQ(result.find("51"), std::string::npos);

  std::remove(inc_path.c_str());
  std::remove(tmp_dir.c_str());
}

static std::string PreprocessedFromTheCommandLine(const std::string& arg) {
  CliOptions opts;
  opts.source_files.push_back(arg);
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  ProtectLicenseLibraries licenses;
  return PreprocessSources({opts, licenses}, mgr, diag).source;
}

TEST(FileAndLineMacroPreprocessing, File_NamesARelativeCommandLineArgument) {
  ScratchWorkingDir cwd;
  cwd.Write("sub/rel.sv", "name `__FILE__\n");
  auto out = PreprocessedFromTheCommandLine("sub/rel.sv");
  EXPECT_NE(out.find("name \"sub/rel.sv\""), std::string::npos) << out;
}

TEST(FileAndLineMacroPreprocessing, File_NamesAnAbsoluteCommandLineArgument) {
  ScratchDir tmp;
  auto path = tmp.Write("abs.sv", "name `__FILE__\n").string();
  auto out = PreprocessedFromTheCommandLine(path);
  EXPECT_NE(out.find("name \"" + path + "\""), std::string::npos) << out;
}

TEST(FileAndLineMacroPreprocessing, File_InAMacroBodyNamesTheFileOfTheUse) {
  IncludeTestDir dir;
  auto inc = dir.WriteFile("use.svh", "used_in_include `F\n");
  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(dir.dir.string());
  Preprocessor pp(f.mgr, f.diag, cfg);
  auto out = pp.Preprocess(f.mgr.AddFile("top.sv",
                                         "`define F `__FILE__\n"
                                         "used_in_top `F\n"
                                         "`include \"use.svh\"\n"));
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("used_in_top \"top.sv\""), std::string::npos) << out;
  EXPECT_NE(out.find("used_in_include \"" + inc.string() + "\""),
            std::string::npos)
      << out;
}
