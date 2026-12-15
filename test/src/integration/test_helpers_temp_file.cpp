#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include <filesystem>
#include <string>

#include "fixture_scratch_dir.h"
#include "fixture_vcd_dump_from_source.h"
#include "fixture_vcd_dump_run.h"
#include "helpers_include_test_dir.h"
#include "helpers_run_files.h"
#include "helpers_temp_file.h"

namespace {

TEST(TestFiles, WhatIsSeededIsWhatIsRead) {
  ScratchDir tmp;
  const std::string kPath = (tmp.dir / "a.txt").string();
  SeedFile(kPath, "first\nsecond");
  EXPECT_EQ(SlurpFile(kPath), "first\nsecond");
}

void Slurp(const std::string& path) { EXPECT_EQ(SlurpFile(path), ""); }

TEST(TestFiles, AFileThatDoesNotOpenFailsTheCaseThatReadsIt) {
  ScratchDir tmp;
  const std::string kPath = (tmp.dir / "absent.txt").string();
  EXPECT_NONFATAL_FAILURE(
      Slurp(kPath), "cannot open " + kPath + ": No such file or directory");
}

TEST(TestFiles, AFileThatCannotBeReadFailsTheCaseThatReadsIt) {
  ScratchDir tmp;
  EXPECT_NONFATAL_FAILURE(
      Slurp(tmp.dir.string()),
      "cannot read " + tmp.dir.string() + ": Is a directory");
}

TEST(TestFiles, AFileThatDoesNotOpenFailsTheCaseThatSeedsIt) {
  ScratchDir tmp;
  const std::string kPath = (tmp.dir / "no_such_dir" / "a.txt").string();
  EXPECT_NONFATAL_FAILURE(
      SeedFile(kPath, "text"),
      "cannot open " + kPath + " to write: No such file or directory");
}

TEST(TestFiles, AScratchFileThatDoesNotOpenFailsTheCaseThatWritesIt) {
  ScratchDir tmp;
  std::filesystem::create_directory(tmp.dir / "taken");
  EXPECT_NONFATAL_FAILURE(tmp.Write("taken", "text"),
                          "taken to write: Is a directory");
}

TEST(TestFiles, AnIncludeFileThatDoesNotOpenFailsTheCaseThatWritesIt) {
  IncludeTestDir tmp;
  std::filesystem::create_directory(tmp.dir / "taken");
  EXPECT_NONFATAL_FAILURE(tmp.WriteFile("taken", "text"),
                          "taken to write: Is a directory");
}

using RunFilesText = RunFilesRun;

TEST_F(RunFilesText, AFileTheRunNeverWroteFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(FileText("absent.txt"),
                          "absent.txt: No such file or directory");
}

using VcdDumpRunText = VcdDumpRunTestBase;

TEST_F(VcdDumpRunText, ADumpTheRunNeverWroteFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(DumpFile("absent.vcd"),
                          "cannot open absent.vcd: No such file or directory");
}

using VcdDumpFromSourceText = VcdDumpFromSourceTestBase;

TEST_F(VcdDumpFromSourceText, ADumpTheRunNeverWroteFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(DumpFile("absent.vcd"),
                          "absent.vcd: No such file or directory");
}

}  // namespace
