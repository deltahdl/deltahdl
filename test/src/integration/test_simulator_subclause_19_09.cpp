#include <gtest/gtest.h>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"
#include "simulator/coverage.h"

using namespace delta;

namespace {

static std::string WriteSnapshot(const std::string& tag, bool second_bin_hit) {
  std::string path = testing::TempDir() + "delta_cov_19_09_" + tag + ".txt";
  std::ofstream out(path);
  out << "CG cg 1\n"
      << "CP x\n"
      << "BIN b0 0 1\n"
      << "BIN b1 1 " << (second_bin_hit ? "2" : "0") << "\n";
  return path;
}

TEST(Coverage, LoadCoverageDbSyscallThenGetCoverageHalf) {
  const std::string kPath = WriteSnapshot("half", false);
  const std::string kSrc =
      "module t;\n"
      "  real cov;\n"
      "  initial begin\n"
      "    $load_coverage_db(\"" +
      kPath +
      "\");\n"
      "    cov = $get_coverage();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_DOUBLE_EQ(RunAndGetReal(kSrc, "cov"), 50.0);
}

TEST(Coverage, LoadCoverageDbSyscallThenGetCoverageFull) {
  const std::string kPath = WriteSnapshot("full", true);
  const std::string kSrc =
      "module t;\n"
      "  real cov;\n"
      "  initial begin\n"
      "    $load_coverage_db(\"" +
      kPath +
      "\");\n"
      "    cov = $get_coverage();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_DOUBLE_EQ(RunAndGetReal(kSrc, "cov"), 100.0);
}

TEST(Coverage, LoadCoverageDbSyscallMissingFileIsNoOp) {
  const std::string kSrc =
      "module t;\n"
      "  real cov;\n"
      "  initial begin\n"
      "    $load_coverage_db(\"/no/such/delta_cov_19_09_missing.txt\");\n"
      "    cov = $get_coverage();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_DOUBLE_EQ(RunAndGetReal(kSrc, "cov"), 100.0);
}

TEST(Coverage, GetCoverageSyscallAggregatesAcrossLoadedTypes) {
  std::string path = testing::TempDir() + "delta_cov_19_09_two_types.txt";
  {
    std::ofstream out(path);
    out << "CG cg_a 1\n"
        << "CP x\n"
        << "BIN a0 0 1\n"
        << "BIN a1 1 2\n"
        << "CG cg_b 1\n"
        << "CP y\n"
        << "BIN b0 0 1\n"
        << "BIN b1 1 0\n";
  }
  const std::string kSrc =
      "module t;\n"
      "  real cov;\n"
      "  initial begin\n"
      "    $load_coverage_db(\"" +
      path +
      "\");\n"
      "    cov = $get_coverage();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_DOUBLE_EQ(RunAndGetReal(kSrc, "cov"), 75.0);
}

TEST(Coverage, LoadCoverageDbSyscallFileNameFromStringVar) {
  const std::string kPath = WriteSnapshot("half_var", false);
  const std::string kSrc =
      "module t;\n"
      "  string f;\n"
      "  real cov;\n"
      "  initial begin\n"
      "    f = \"" +
      kPath +
      "\";\n"
      "    $load_coverage_db(f);\n"
      "    cov = $get_coverage();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_DOUBLE_EQ(RunAndGetReal(kSrc, "cov"), 50.0);
}

TEST(Coverage, LoadCoverageDbSyscallMalformedFileIsNoOp) {
  std::string path = testing::TempDir() + "delta_cov_19_09_malformed.txt";
  {
    std::ofstream out(path);
    out << "BIN orphan 0 1\n";
  }
  const std::string kSrc =
      "module t;\n"
      "  real cov;\n"
      "  initial begin\n"
      "    $load_coverage_db(\"" +
      path +
      "\");\n"
      "    cov = $get_coverage();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_DOUBLE_EQ(RunAndGetReal(kSrc, "cov"), 100.0);
}

static std::string FileText(const std::string& path) {
  std::ifstream in(path);
  std::stringstream text;
  text << in.rdbuf();
  return text.str();
}

static std::string CovergroupRun(const std::string& items,
                                 const std::string& body) {
  return "module t;\n"
         "  covergroup cg with function sample(bit [1:0] a, bit b);\n" +
         items +
         "  endgroup\n"
         "  cg c = new;\n"
         "  initial begin\n" +
         body +
         "  end\n"
         "endmodule\n";
}

TEST(Coverage, TheRunSavesItsDatabaseForALaterRunToLoad) {
  const std::string kPath =
      testing::TempDir() + "delta_cov_19_09_round_trip.db";
  const std::string kItems =
      "    cp: coverpoint a;\n"
      "    ct: coverpoint a { bins t = (0 => 1); }\n";
  std::remove(kPath.c_str());
  SimFixture first;
  RunCapture(CovergroupRun(kItems, "    $set_coverage_db_name(\"" + kPath +
                                       "\");\n"
                                       "    c.sample(0, 0); c.sample(1, 0);\n"),
             first);
  first.ctx.CoverageData().SaveNamedCoverageDb();
  const std::string kSaved = FileText(kPath);
  SimFixture second;
  EXPECT_EQ(
      RunCapture(CovergroupRun(kItems, "    $load_coverage_db(\"" + kPath +
                                           "\");\n    c.sample(2, 0);\n"
                                           "    $display(\"%0.2f %0.2f\", "
                                           "$get_coverage(), "
                                           "cg::get_coverage());\n"),
                 second),
      "87.50 87.50\n");
  second.ctx.CoverageData().SaveNamedCoverageDb();
  EXPECT_EQ(FileText(kPath), kSaved);
  std::remove(kPath.c_str());
}

TEST(Coverage, TheSavedDatabaseCarriesCrossBinHits) {
  const std::string kPath = testing::TempDir() + "delta_cov_19_09_cross.db";
  const std::string kItems =
      "    ca: coverpoint a { bins lo = {0}; bins hi = {[1:3]}; }\n"
      "    cb: coverpoint b;\n"
      "    x: cross ca, cb;\n";
  std::remove(kPath.c_str());
  SimFixture first;
  RunCapture(CovergroupRun(kItems, "    $set_coverage_db_name(\"" + kPath +
                                       "\");\n    c.sample(0, 0);\n"),
             first);
  first.ctx.CoverageData().SaveNamedCoverageDb();
  SimFixture second;
  EXPECT_EQ(
      RunCapture(CovergroupRun(kItems, "    $load_coverage_db(\"" + kPath +
                                           "\");\n"
                                           "    $display(\"%0.2f\", "
                                           "cg::x::get_coverage());\n"),
                 second),
      "25.00\n");
  std::remove(kPath.c_str());
}

static std::string LoadRecordThenSample(const std::string& record) {
  const std::string kPath = testing::TempDir() + "delta_cov_19_09_bad.db";
  {
    std::ofstream out(kPath);
    out << record;
  }
  SimFixture f;
  std::string printed =
      RunCapture(CovergroupRun("    cp: coverpoint a;\n",
                               "    $load_coverage_db(\"" + kPath +
                                   "\");\n    c.sample(0, 0);\n"
                                   "    $display(\"%0.2f\", "
                                   "cg::get_coverage());\n"),
                 f);
  std::remove(kPath.c_str());
  return printed;
}

TEST(Coverage, ACrossRecordOutsideItsEnclosingRecordFailsTheLoad) {
  for (const std::string kRecord :
       {"CR x\n", "CG t.c 1\nXBIN <lo,auto[0]> 1\n", "CG t.c 1\nCR\n",
        "CG t.c 1\nCR x\nXBIN b\n"}) {
    EXPECT_EQ(LoadRecordThenSample(kRecord), "25.00\n") << kRecord;
  }
}

TEST(Coverage, ATypeRecordOutsideAnInstanceRecordFailsTheLoad) {
  for (const std::string kRecord : {"TY cg\n", "CG g 1\nTY"}) {
    EXPECT_EQ(LoadRecordThenSample(kRecord), "25.00\n") << kRecord;
  }
}

TEST(Coverage, AnEmptyDatabaseLeavesTheLiveCoverage) {
  EXPECT_EQ(LoadRecordThenSample(""), "25.00\n");
}

static std::string InstanceRun(const std::string& inst,
                               const std::string& options,
                               const std::string& body) {
  return "module t;\n"
         "  bit [1:0] x;\n"
         "  covergroup cg;\n" +
         options +
         "    px: coverpoint x { bins b1 = {1}; bins b2 = {2}; }\n"
         "  endgroup\n"
         "  cg " +
         inst +
         " = new;\n"
         "  initial begin\n" +
         body +
         "  end\n"
         "endmodule\n";
}

static std::string SaveAsGThenLoadIntoH(const std::string& path,
                                        const std::string& options,
                                        const std::string& after) {
  SimFixture first;
  RunCapture(InstanceRun("g", options,
                         "    $set_coverage_db_name(\"" + path +
                             "\");\n    x = 1; g.sample();\n"),
             first);
  first.ctx.CoverageData().SaveNamedCoverageDb();
  SimFixture second;
  return RunCapture(
      InstanceRun("h", options,
                  "    $load_coverage_db(\"" + path +
                      "\");\n"
                      "    $display(\"%0.2f\", cg::get_coverage());\n"
                      "    x = 2; h.sample();\n" +
                      after),
      second);
}

TEST(Coverage, LoadedCoverageAddsToTheBinCountsOfItsType) {
  const std::string kPath = testing::TempDir() + "delta_cov_19_09_inst.db";
  EXPECT_EQ(SaveAsGThenLoadIntoH(kPath, "",
                                 "    $display(\"%0.2f %0.2f\", "
                                 "cg::get_coverage(), "
                                 "h.get_inst_coverage());\n"),
            "50.00\n100.00 50.00\n");
  std::remove(kPath.c_str());
}

TEST(Coverage, LoadedCoverageJoinsTheMergedUnionOfItsType) {
  const std::string kPath = testing::TempDir() + "delta_cov_19_09_merge.db";
  EXPECT_EQ(
      SaveAsGThenLoadIntoH(kPath, "    type_option.merge_instances = 1;\n",
                           "    $display(\"%0.2f %0.2f %0.2f\", "
                           "cg::get_coverage(), "
                           "cg::px::get_coverage(), "
                           "h.get_inst_coverage());\n"),
      "50.00\n100.00 100.00 100.00\n");
  std::remove(kPath.c_str());
}

TEST(Coverage, SavedInstanceRecordsItsCovergroupType) {
  const std::string kPath = testing::TempDir() + "delta_cov_19_09_type.db";
  SimFixture f;
  RunCapture(InstanceRun("g", "", "    x = 1; g.sample();\n"), f);
  f.ctx.CoverageData().SaveCoverageDbFile(kPath);
  EXPECT_EQ(FileText(kPath).substr(0, 14), "CG g 1\nTY cg\nC");
  std::remove(kPath.c_str());
}

static void SaveGCoveringB1(const std::string& path) {
  SimFixture first;
  RunCapture(InstanceRun("g", "",
                         "    $set_coverage_db_name(\"" + path +
                             "\");\n    x = 1; g.sample();\n"),
             first);
  first.ctx.CoverageData().SaveNamedCoverageDb();
}

TEST(Coverage, ALoadedRecordStaysOutOfTheInstanceBuiltBeforeIt) {
  const std::string kPath = testing::TempDir() + "delta_cov_19_09_before.db";
  SaveGCoveringB1(kPath);
  SimFixture second;
  EXPECT_EQ(RunCapture(InstanceRun("g", "",
                                   "    $load_coverage_db(\"" + kPath +
                                       "\");\n"
                                       "    x = 2; g.sample();\n"
                                       "    $display(\"%0.2f %0.2f\", "
                                       "cg::get_coverage(), "
                                       "g.get_inst_coverage());\n"),
                       second),
            "100.00 50.00\n");
  std::remove(kPath.c_str());
}

TEST(Coverage, BothBuildOrdersReadTheSameCoverage) {
  const std::string kPath = testing::TempDir() + "delta_cov_19_09_after.db";
  SaveGCoveringB1(kPath);
  SimFixture second;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  bit [1:0] x;\n"
                 "  covergroup cg;\n"
                 "    px: coverpoint x { bins b1 = {1}; bins b2 = {2}; }\n"
                 "  endgroup\n"
                 "  cg g;\n"
                 "  initial begin\n"
                 "    $load_coverage_db(\"" +
                     kPath +
                     "\");\n"
                     "    g = new;\n"
                     "    x = 2; g.sample();\n"
                     "    $display(\"%0.2f %0.2f\", cg::get_coverage(), "
                     "g.get_inst_coverage());\n"
                     "  end\n"
                     "endmodule\n",
                 second),
      "100.00 50.00\n");
  std::remove(kPath.c_str());
}

TEST(Coverage, ALoadedTypeAbsentFromTheRunIsSavedAgain) {
  const std::string kFirst = testing::TempDir() + "delta_cov_19_09_absent.db";
  const std::string kSecond =
      testing::TempDir() + "delta_cov_19_09_absent_resaved.db";
  std::remove(kSecond.c_str());
  SaveGCoveringB1(kFirst);
  SimFixture resave;
  RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    $load_coverage_db(\"" +
          kFirst + "\");\n    $set_coverage_db_name(\"" + kSecond +
          "\");\n"
          "  end\n"
          "endmodule\n",
      resave);
  resave.ctx.CoverageData().SaveNamedCoverageDb();
  SimFixture reload;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  initial begin\n"
                       "    $load_coverage_db(\"" +
                           kSecond +
                           "\");\n"
                           "    $display(\"%0.2f\", $get_coverage());\n"
                           "  end\n"
                           "endmodule\n",
                       reload),
            "50.00\n");
  std::remove(kFirst.c_str());
  std::remove(kSecond.c_str());
}

struct CallingContext {
  const char* open;
  const char* helpers;
  const char* name_db;
  const char* load_db;
  const char* overall;
  const char* close;
};

const CallingContext kInFunction = {
    "module t;\n",
    "  function automatic void name_db(string p);\n"
    "    $set_coverage_db_name(p);\n"
    "  endfunction\n"
    "  function automatic void load_db(string p);\n"
    "    $load_coverage_db(p);\n"
    "  endfunction\n"
    "  function automatic real overall();\n"
    "    return $get_coverage();\n"
    "  endfunction\n",
    "name_db",
    "load_db",
    "overall()",
    "endmodule\n"};

const CallingContext kInTask = {"module t;\n",
                                "  real r;\n"
                                "  task automatic name_db(string p);\n"
                                "    $set_coverage_db_name(p);\n"
                                "  endtask\n"
                                "  task automatic load_db(string p);\n"
                                "    $load_coverage_db(p);\n"
                                "    r = $get_coverage();\n"
                                "  endtask\n",
                                "name_db",
                                "load_db",
                                "r",
                                "endmodule\n"};

const CallingContext kInClassMethod = {
    "class D;\n"
    "  function void name_db(string p);\n"
    "    $set_coverage_db_name(p);\n"
    "  endfunction\n"
    "  function void load_db(string p);\n"
    "    $load_coverage_db(p);\n"
    "  endfunction\n"
    "  function real overall();\n"
    "    return $get_coverage();\n"
    "  endfunction\n"
    "endclass\n"
    "module t;\n",
    "  D d = new;\n",
    "d.name_db",
    "d.load_db",
    "d.overall()",
    "endmodule\n"};

const CallingContext kInProgram = {"program t;\n",          "",
                                   "$set_coverage_db_name", "$load_coverage_db",
                                   "$get_coverage()",       "endprogram\n"};

std::string ContextRun(const CallingContext& ctx, const std::string& body) {
  return std::string(ctx.open) +
         "  covergroup cg with function sample(bit [1:0] a);\n"
         "    coverpoint a { bins b[] = {[0:3]}; }\n"
         "  endgroup\n"
         "  cg c = new;\n" +
         ctx.helpers + "  initial begin\n" + body + "  end\n" + ctx.close;
}

std::string SaveThenLoadIn(const CallingContext& ctx, const std::string& path) {
  std::remove(path.c_str());
  SimFixture first;
  RunCapture(ContextRun(ctx, std::string("    ") + ctx.name_db + "(\"" + path +
                                 "\");\n    c.sample(0); c.sample(1);\n"),
             first);
  first.ctx.CoverageData().SaveNamedCoverageDb();
  SimFixture second;
  std::string printed =
      RunCapture(ContextRun(ctx, std::string("    c.sample(2);\n    ") +
                                     ctx.load_db + "(\"" + path +
                                     "\");\n"
                                     "    $display(\"%0.2f %0.2f\", " +
                                     ctx.overall + ", cg::get_coverage());\n"),
                 second);
  std::remove(path.c_str());
  return printed;
}

TEST(Coverage, DatabaseTasksCalledFromAFunction) {
  EXPECT_EQ(SaveThenLoadIn(kInFunction,
                           testing::TempDir() + "delta_cov_19_09_func.db"),
            "75.00 75.00\n");
}

TEST(Coverage, DatabaseTasksCalledFromATask) {
  EXPECT_EQ(
      SaveThenLoadIn(kInTask, testing::TempDir() + "delta_cov_19_09_task.db"),
      "75.00 75.00\n");
}

TEST(Coverage, DatabaseTasksCalledFromAClassMethod) {
  EXPECT_EQ(SaveThenLoadIn(kInClassMethod,
                           testing::TempDir() + "delta_cov_19_09_class.db"),
            "75.00 75.00\n");
}

TEST(Coverage, DatabaseTasksCalledFromAProgramBlock) {
  EXPECT_EQ(SaveThenLoadIn(kInProgram,
                           testing::TempDir() + "delta_cov_19_09_prog.db"),
            "75.00 75.00\n");
}

}  // namespace
