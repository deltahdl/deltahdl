#include <gtest/gtest.h>

#include <cstdio>
#include <string>

#include "fixture_simulator.h"
#include "helpers_temp_file.h"

using namespace delta;

namespace {

static std::string SavedDatabase(const std::string& src,
                                 const std::string& name) {
  const std::string kPath = testing::TempDir() + name;
  SimFixture f;
  RunCapture(src, f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
  f.ctx.CoverageData().SetCoverageDbName(kPath);
  f.ctx.CoverageData().SaveNamedCoverageDb();
  std::string text = SlurpFile(kPath);
  std::remove(kPath.c_str());
  return text;
}

TEST(CoverageOptionSim, AnInstanceWithPerInstanceIsSavedInTheDatabase) {
  const std::string kSaved = SavedDatabase(
      "module top;\n"
      "  bit [1:0] v;\n"
      "  covergroup cg;\n"
      "    option.per_instance = 1;\n"
      "    coverpoint v { bins lo = {0}; bins hi = {3}; }\n"
      "  endgroup\n"
      "  cg kfirst = new, ksecond = new;\n"
      "  initial begin\n"
      "    v = 0; kfirst.sample(); v = 3; ksecond.sample();\n"
      "  end\n"
      "endmodule\n",
      "delta_cov_19_07_per_instance.db");
  EXPECT_NE(kSaved.find("kfirst"), std::string::npos);
  EXPECT_NE(kSaved.find("ksecond"), std::string::npos);
}

TEST(CoverageOptionSim, DISABLED_AnInstancesGoalAndCommentAreSaved) {
  const std::string kSaved = SavedDatabase(
      "module top;\n"
      "  bit a, b;\n"
      "  covergroup cg;\n"
      "    option.goal = 83; option.comment = \"inst note\";\n"
      "    ca: coverpoint a { option.goal = 61; option.comment = \"cp note\"; "
      "}\n"
      "    cb: coverpoint b;\n"
      "    x: cross ca, cb { option.goal = 47; option.comment = \"x note\"; }\n"
      "  endgroup\n"
      "  cg c = new, c2 = new;\n"
      "  initial begin\n"
      "    c2.option.goal = 29; c2.option.comment = \"second note\";\n"
      "    a = 0; b = 0; c.sample();\n"
      "  end\n"
      "endmodule\n",
      "delta_cov_19_07_goal.db");
  for (const char* text : {"inst note", "cp note", "x note", "second note",
                           " 83", " 61", " 47", " 29"}) {
    EXPECT_NE(kSaved.find(text), std::string::npos) << text;
  }
}

TEST(CoverageOptionSim, MissingCrossBinsAreSavedInTheDatabase) {
  const std::string kSaved = SavedDatabase(
      "module top;\n"
      "  bit a, b;\n"
      "  covergroup cg;\n"
      "    ca: coverpoint a; cb: coverpoint b;\n"
      "    x: cross ca, cb { option.cross_num_print_missing = 2; "
      "}\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin a = 0; b = 0; c.sample(); end\n"
      "endmodule\n",
      "delta_cov_19_07_missing.db");
  EXPECT_NE(kSaved.find("<auto[0],auto[1]>"), std::string::npos);
  EXPECT_NE(kSaved.find("<auto[1],auto[0]>"), std::string::npos);
}

}  // namespace
